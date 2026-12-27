/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Sketches.SketchArith.SketchBuild.FiniteBoundedDifferences

@[expose] public section

/-!
# Hoeffding bounds for empirical means on a finite sample space

The finite distribution `p` gives an independent sample record through `p.probOf`.
Only outcomes of positive probability need to obey the range restriction. In particular,
one can assign arbitrary values to outcomes that a measurement never produces.

The results apply to observations on finite types in any universe. The tail events use
non-strict inequalities and count samples of `p`. A separate argument is needed to account
for the cost of preparing or measuring one sample.

## Main statements

* `hoeffding_mgf` bounds the centered exponential moment on the support of the law.
* `subgaussian_avg` gives a two-sided bound from a centered sub-Gaussian moment bound.
* `hoeffding_avg_upper`, `hoeffding_avg_lower` and `hoeffding_avg` give one-sided and two-sided
  bounds for an observable in a nondegenerate interval.
* `avg_error_prob_eq_zero_of_const` handles observables that are constant almost surely.
* `hoeffding_avg_of_samples` turns a sample size condition into a bound on failure probability.
-/

namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist

open Qatlib.Concepts.SketchArith.SketchBuild (finite_hoeffding_centered_mgf)

variable {X : Type*} [Fintype X]

private theorem bounds_ordered (p : FinDist X) (f : X → ℝ) {a b : ℝ}
    (hf : ∀ x, 0 < p.prob x → f x ∈ Set.Icc a b) : a ≤ b := by
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (p.sum_one.trans_ne one_ne_zero)
  have h := hf x ((p.nonneg x).lt_of_ne hx.symm)
  exact h.1.trans h.2

/-- If `f` takes values in `[a, b]` on the support of `p`, its centered exponential moment
is at most `exp (t² (b - a)² / 8)` for every real `t`, including when `a = b`. -/
theorem hoeffding_mgf (p : FinDist X) (f : X → ℝ) {a b : ℝ}
    (hf : ∀ x, 0 < p.prob x → f x ∈ Set.Icc a b) (t : ℝ) :
    p.expect (fun x => Real.exp (t * (f x - p.expect f))) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  classical
  have hab := bounds_ordered p f hf
  -- Change only values of zero mass before transporting to the finite ordinal.
  let g := fun x => if 0 < p.prob x then f x else a
  have hg (x) : g x ∈ Set.Icc a b := by
    by_cases hx : 0 < p.prob x
    · simpa only [g, ite_eq_left hx] using hf x hx
    · simp only [g, ite_eq_right hx, Set.mem_Icc, le_refl, true_and, hab]
  have same (k : ℝ → ℝ) : p.expect (fun x => k (g x)) = p.expect (fun x => k (f x)) := by
    apply Finset.sum_congr rfl
    intro x _
    rcases (p.nonneg x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul, zero_mul]
    · simp only [g, ite_eq_left hx]
  let e := (Fintype.equivFin X).symm
  let q : FinDist (Fin (Fintype.card X)) :=
    { prob := fun i => p.prob (e i)
      nonneg := fun i => p.nonneg (e i)
      sum_one := (e.sum_comp p.prob).trans p.sum_one }
  have agree (k : X → ℝ) : q.expect (fun i => k (e i)) = p.expect k :=
    e.sum_comp (fun x => p.prob x * k x)
  have he := finite_hoeffding_centered_mgf _ q (fun i => g (e i)) a b t hab (fun i => hg (e i))
  have hmean : p.expect g = p.expect f := same id
  rw [agree g, hmean] at he
  rw [← same (fun y => Real.exp (t * (y - p.expect f)))]
  exact (agree (fun x => Real.exp (t * (g x - p.expect f)))).symm.le.trans he

private theorem subgaussian_avg_upper (p : FinDist X) (f : X → ℝ)
    {v : ℝ} (hv : 0 < v)
    (hmgf : ∀ t : ℝ, p.expect (fun x => Real.exp (t * (f x - p.expect f))) ≤
      Real.exp (t ^ 2 * v / 2))
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    p.probEvent (fun ω : Fin n → X => ε ≤ avg f ω - p.expect f) ≤
      Real.exp (-(n * ε ^ 2 / (2 * v))) := by
  -- This Chernoff parameter minimizes the quadratic exponent for the upper tail.
  let t := ε / v
  let g := fun x => Real.exp (t * (f x - p.expect f))
  have ht : 0 ≤ t := div_nonneg hε hv.le
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hg : 0 ≤ p.expect g :=
    Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (Real.exp_pos _).le
  have hopt : Real.exp (-(n * ε ^ 2 / (2 * v))) * Real.exp (t * (n * ε)) =
      Real.exp (t ^ 2 * v / 2) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    dsimp only [t]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t * (n * ε)))
  rw [hopt, probEvent, Finset.sum_mul]
  let E := fun ω : Fin n → X => ε ≤ avg f ω - p.expect f
  calc
    _ ≤ ∑ ω ∈ Finset.univ.filter E, p.probOf ω * ∏ i, g (ω i) := by
      apply Finset.sum_le_sum
      intro ω hω
      have he : ε ≤ avg f ω - p.expect f := (Finset.mem_filter.mp hω).2
      have hsum := (le_div_iff₀ hn').mp (le_sub_iff_add_le.mp he)
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => p.nonneg _)
      simp only [g, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ ht
      linarith
    _ ≤ ∑ ω : Fin n → X, p.probOf ω * ∏ i, g (ω i) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ω _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => p.nonneg _)
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    _ = p.expect g ^ n := by
      rw [p.expect_prod (fun _ : Fin n => g)]
      simp only [expect, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := pow_le_pow_left₀ hg (hmgf t) n

private theorem subgaussian_avg_lower (p : FinDist X) (f : X → ℝ)
    {v : ℝ} (hv : 0 < v)
    (hmgf : ∀ t : ℝ, p.expect (fun x => Real.exp (t * (f x - p.expect f))) ≤
      Real.exp (t ^ 2 * v / 2))
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    p.probEvent (fun ω : Fin n → X => ε ≤ p.expect f - avg f ω) ≤
      Real.exp (-(n * ε ^ 2 / (2 * v))) := by
  have hmean : p.expect (fun x => -f x) = -p.expect f := by
    simp [expect]
  have havg (ω : Fin n → X) : avg (fun x => -f x) ω = -avg f ω := by
    simp [avg, neg_div]
  have hneg (t : ℝ) :
      p.expect (fun x => Real.exp (t * (-f x - p.expect (fun y => -f y)))) ≤
        Real.exp (t ^ 2 * v / 2) := by
    simpa only [hmean, neg_sub_neg, neg_mul, ← mul_neg, neg_sub, neg_sq] using hmgf (-t)
  simpa only [hmean, havg, neg_sub_neg] using
    subgaussian_avg_upper p (fun x => -f x) hv hneg hn hε

/-- For a centered exponential moment bounded by `exp (t² v / 2)` for all real `t` with
positive variance proxy `v`, the probability of an absolute sample mean error at least `ε`
is at most `2 exp (-n ε² / (2 v))`. -/
theorem subgaussian_avg (p : FinDist X) (f : X → ℝ)
    {v : ℝ} (hv : 0 < v)
    (hmgf : ∀ t : ℝ, p.expect (fun x => Real.exp (t * (f x - p.expect f))) ≤
      Real.exp (t ^ 2 * v / 2))
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    p.probEvent (fun ω : Fin n → X => ε ≤ |avg f ω - p.expect f|) ≤
      2 * Real.exp (-(n * ε ^ 2 / (2 * v))) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (subgaussian_avg_upper p f hv hmgf hn hε)
    (subgaussian_avg_lower p f hv hmgf hn hε))
  simp only [probEvent, Finset.sum_filter, ← Finset.sum_add_distrib,
    abs_eq_max_neg, le_max_iff, neg_sub]
  apply Finset.sum_le_sum
  intro ω _
  have hp : 0 ≤ p.probOf ω := Finset.prod_nonneg fun _ _ => p.nonneg _
  by_cases h : ε ≤ avg f ω - p.expect f <;>
    by_cases k : ε ≤ p.expect f - avg f ω <;> simp [h, k, hp]

private theorem bounded_subgaussian (p : FinDist X) (f : X → ℝ) {a b : ℝ}
    (hf : ∀ x, 0 < p.prob x → f x ∈ Set.Icc a b) (t : ℝ) :
    p.expect (fun x => Real.exp (t * (f x - p.expect f))) ≤
      Real.exp (t ^ 2 * ((b - a) ^ 2 / 4) / 2) := by
  rw [show t ^ 2 * ((b - a) ^ 2 / 4) / 2 = t ^ 2 * (b - a) ^ 2 / 8 by ring]
  exact p.hoeffding_mgf f hf t

private theorem hoeffding_exponent {a b : ℝ} (hab : a < b) (n : ℕ) (ε : ℝ) :
    -((n : ℝ) * ε ^ 2 / (2 * ((b - a) ^ 2 / 4))) = -2 * n * ε ^ 2 / (b - a) ^ 2 := by
  have h := sub_pos.mpr hab
  field_simp
  ring

/-- If `f` lies in `[a, b]` on the support of `p` and `a < b`, the chance that the mean of
`n` independent observations exceeds its expectation by at least `ε` is bounded by
`exp (-2 n ε² / (b - a)²)`. -/
theorem hoeffding_avg_upper (p : FinDist X) (f : X → ℝ) {a b : ℝ}
    (hab : a < b) (hf : ∀ x, 0 < p.prob x → f x ∈ Set.Icc a b)
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    p.probEvent (fun ω : Fin n → X => ε ≤ avg f ω - p.expect f) ≤
      Real.exp (-2 * n * ε ^ 2 / (b - a) ^ 2) := by
  rw [← hoeffding_exponent hab]
  exact subgaussian_avg_upper p f (div_pos (sq_pos_of_pos (sub_pos.mpr hab)) (by norm_num))
    (bounded_subgaussian p f hf) hn hε

/-- The lower tail of the mean of `n` independent observations obeys the same Hoeffding
bound when the range constraint holds on the support of `p`. -/
theorem hoeffding_avg_lower (p : FinDist X) (f : X → ℝ) {a b : ℝ}
    (hab : a < b) (hf : ∀ x, 0 < p.prob x → f x ∈ Set.Icc a b)
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    p.probEvent (fun ω : Fin n → X => ε ≤ p.expect f - avg f ω) ≤
      Real.exp (-2 * n * ε ^ 2 / (b - a) ^ 2) := by
  rw [← hoeffding_exponent hab]
  exact subgaussian_avg_lower p f (div_pos (sq_pos_of_pos (sub_pos.mpr hab)) (by norm_num))
    (bounded_subgaussian p f hf) hn hε

/-- For independent observations in `[a, b]` almost surely, with `a < b`, the absolute error
of the sample mean is at least `ε` with probability at most `2 exp (-2 n ε² / (b - a)²)`. -/
theorem hoeffding_avg (p : FinDist X) (f : X → ℝ) {a b : ℝ}
    (hab : a < b) (hf : ∀ x, 0 < p.prob x → f x ∈ Set.Icc a b)
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    p.probEvent (fun ω : Fin n → X => ε ≤ |avg f ω - p.expect f|) ≤
      2 * Real.exp (-2 * n * ε ^ 2 / (b - a) ^ 2) := by
  rw [← hoeffding_exponent hab]
  exact subgaussian_avg p f (div_pos (sq_pos_of_pos (sub_pos.mpr hab)) (by norm_num))
    (bounded_subgaussian p f hf) hn hε

/-- If every positive-probability observation equals `c`, then the sample mean equals the
population mean with certainty at every positive sample size. This handles a zero-width
range without dividing by its width. -/
theorem avg_error_prob_eq_zero_of_const (p : FinDist X) (f : X → ℝ) {c : ℝ}
    (hf : ∀ x, 0 < p.prob x → f x = c) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    p.probEvent (fun ω : Fin n → X => ε ≤ |avg f ω - p.expect f|) = 0 := by
  have hmean : p.expect f = c := by
    calc
      _ = ∑ x, p.prob x * c := by
        apply Finset.sum_congr rfl
        intro x _
        rcases (p.nonneg x).eq_or_lt with hx | hx
        · rw [← hx, zero_mul, zero_mul]
        · rw [hf x hx]
      _ = c := by rw [← Finset.sum_mul, p.sum_one, one_mul]
  apply Finset.sum_eq_zero
  intro ω hω
  by_contra hne
  have hv (i : Fin n) : f (ω i) = c := by
    have h : p.prob (ω i) ≠ 0 := Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ _)
    exact hf _ ((p.nonneg _).lt_of_ne h.symm)
  have hsample : avg f ω = c := by
    simp only [avg, hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ c (Nat.cast_pos.mpr hn).ne'
  have hbad : ε ≤ |avg f ω - p.expect f| := (Finset.mem_filter.mp hω).2
  rw [hsample, hmean, sub_self, abs_zero] at hbad
  exact hε.not_ge hbad

/-- A positive integer sample size satisfying `2 n ε² ≥ (b - a)² log (2 / δ)` suffices
for absolute error strictly below `ε` with failure probability at most `δ`.
The observable need only lie in `[a, b]` on the support, and `a = b` is allowed. -/
theorem hoeffding_avg_of_samples (p : FinDist X) (f : X → ℝ) {a b : ℝ}
    (hf : ∀ x, 0 < p.prob x → f x ∈ Set.Icc a b)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs : (b - a) ^ 2 * Real.log (2 / δ) ≤ 2 * n * ε ^ 2) :
    p.probEvent (fun ω : Fin n → X => ε ≤ |avg f ω - p.expect f|) ≤ δ := by
  rcases (bounds_ordered p f hf).eq_or_lt with rfl | hab
  · rw [p.avg_error_prob_eq_zero_of_const f (fun x hx => le_antisymm (hf x hx).2 (hf x hx).1) hn hε]
    exact hδ.le
  refine (p.hoeffding_avg f hab hf hn hε.le).trans ?_
  have hlog := (le_div_iff₀' (sq_pos_of_pos (sub_pos.mpr hab))).mpr hs
  have hexp := (Real.log_le_iff_le_exp (by positivity : 0 < 2 / δ)).mp hlog
  rw [neg_mul, neg_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀' hδ).mp hexp

end Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
