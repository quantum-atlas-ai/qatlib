/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Confidence for every median of independent estimates

A record may consist of an entire batch. Observables can use the same records.
A bound on the mean square error of one estimate controls every median,
including the interval between the two central values for an even sample size.

## Main statements

* `exists_median` gives a sample value satisfying both median inequalities.
* `half_bad_bound` applies to any event requiring at least half of the samples to be bad.
* `all_medians_confidence` gives simultaneous confidence for a finite family of scores.
-/

namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds

open scoped Classical BigOperators
variable {K : ℕ}

/-- At least half of the data are on each weak side of the specified value. -/
def IsSampleMedian (x : Fin K → ℝ) (m : ℝ) : Prop :=
  K ≤ 2 * (Finset.univ.filter fun i => x i ≤ m).card ∧
    K ≤ 2 * (Finset.univ.filter fun i => m ≤ x i).card

/-- A median exists and all choices have the requested absolute accuracy. -/
def MediansWithin (x : Fin K → ℝ) (t ε : ℝ) : Prop :=
  (∃ m, IsSampleMedian x m) ∧ ∀ m, IsSampleMedian x m → |m - t| ≤ ε

/-- The least data value with sufficiently many observations below or equal to it
also has at least half of the observations above or equal to it. -/
theorem exists_median (x : Fin K → ℝ) (hk : 0 < K) :
    ∃ m, IsSampleMedian x m := by
  let U := (Finset.univ : Finset (Fin K))
  have hu : U.card = K := Finset.card_univ.trans (Fintype.card_fin _)
  have hn : U.Nonempty := ⟨⟨0,hk⟩, Finset.mem_univ _⟩
  let cand := U.filter fun i => K ≤ 2 * (U.filter fun j => x j ≤ x i).card
  have hc : cand.Nonempty := by
    obtain ⟨a,ha,ht⟩ := U.exists_max_image x hn
    refine ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩⟩
    rw [Finset.filter_true_of_mem ht,hu]
    omega
  obtain ⟨i,hi,hm⟩ := cand.exists_min_image x hc
  refine ⟨x i,(Finset.mem_filter.mp hi).2,?_⟩
  change K ≤ 2 * (U.filter fun j => x i ≤ x j).card
  have hp := Finset.card_filter_add_card_filter_not (s := U) (fun j => x i ≤ x j)
  simp only [not_le,hu] at hp
  by_contra! hl
  let V := U.filter fun j => x j < x i
  have hv : K ≤ 2 * V.card := by unfold V; omega
  obtain ⟨a,ha,ht⟩ := V.exists_max_image x (Finset.card_pos.mp (by omega))
  have he : V ⊆ U.filter (fun j => x j ≤ x a) := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht j hj⟩
  have hs : a ∈ cand := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hv.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card he))⟩
  exact (Finset.mem_filter.mp ha).2.not_ge (hm a hs)

/-- If any median misses the interval then at least half the observations miss it. -/
theorem half_bad_of_median_failure {x : Fin K → ℝ} (hk : 0 < K) {t ε : ℝ}
    (h : ¬ MediansWithin x t ε) :
    K ≤ 2 * (Finset.univ.filter fun i => ε < |x i - t|).card := by
  have hn : ¬ ∀ m, IsSampleMedian x m → |m - t| ≤ ε :=
    fun ht => h ⟨exists_median x hk, ht⟩
  push Not at hn
  obtain ⟨m,⟨hl,hr⟩,he⟩ := hn
  rcases lt_abs.mp he with hright|hleft
  · refine hr.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro j hj
    have ha := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_abs.mpr (Or.inl (by linarith))⟩
  · refine hl.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro j hj
    have ha := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_abs.mpr (Or.inr (by linarith))⟩

variable {X : Type} [Fintype X]

/-- A failure event requiring at least half of the independent observations
to be bad has probability at most two to the negative sample count, provided
each observation has failure probability at most one sixteenth. -/
theorem half_bad_bound (q : FinDist X) {B : ℕ} (bad : X → Prop) [DecidablePred bad]
    (hc : (∑ x ∈ Finset.univ.filter bad, q.prob x) ≤ 1/16)
    (event : (Fin B → X) → Prop) [DecidablePred event]
    (many : ∀ ω, event ω → B ≤ 2 * (Finset.univ.filter fun j => bad (ω j)).card) :
    q.probEvent event ≤ (1/2:ℝ)^B := by
  let weight := fun y : X => if bad y then (16:ℝ) else 1
  have hw : q.expect weight ≤ 2 := by
    have point (x : X) : q.prob x * weight x =
        q.prob x + 15*(if bad x then q.prob x else 0) := by
      dsimp [weight]; split_ifs <;> ring
    simp only [FinDist.expect, point, Finset.sum_add_distrib, q.sum_one, ← Finset.mul_sum,
      ← Finset.sum_filter]
    change 1 + 15 * (∑ x ∈ Finset.univ.filter bad, q.prob x) ≤ 2
    linarith
  have major (ω : Fin B → X) :
      (if event ω then (1:ℝ) else 0) ≤ (∏ j, weight (ω j)) / 4^B := by
    have pos (j : Fin B) : 0 ≤ weight (ω j) := by dsimp [weight]; split_ifs <;> norm_num
    by_cases h : event ω
    · rw [ite_eq_left h, le_div_iff₀ (by positivity), one_mul]
      have nh := many ω h
      have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) nh
      simpa only [weight, Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
        pow_mul, show (4:ℝ)^2=16 by norm_num] using hp
    · rw [ite_eq_right h]
      exact div_nonneg (Finset.prod_nonneg fun j _ => pos j) (by positivity)
  change q.probEvent event ≤ _
  calc
    _ = ∑ ω, q.probOf ω*(if event ω then 1 else 0) := by
      simp only [FinDist.probEvent, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    _ ≤ ∑ ω, q.probOf ω*((∏ j, weight (ω j))/4^B) := Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (major ω) (Finset.prod_nonneg fun j _ => q.nonneg (ω j))
    _ = (q.expect weight)^B/4^B := by
      simp only [← mul_div_assoc, ← Finset.sum_div]
      rw [q.expect_prod (fun (_ : Fin B) x => weight x)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, FinDist.expect]
    _ ≤ (2:ℝ)^B/4^B := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => mul_nonneg (q.nonneg x)
        (by dsimp [weight]; split_ifs <;> norm_num)) hw B) (by positivity)
    _ = _ := by rw [← div_pow]; norm_num

/-- A logarithmic batch budget converts the sharper finite tail
to the requested failure probability. -/
theorem half_power_confidence {B : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hcount : 2*Real.log (1/δ) ≤ B) : (1/2:ℝ)^B ≤ δ := by
  calc
    _ ≤ (Real.exp (-1/2))^B := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (-1/2:ℝ)]) _
    _ = Real.exp ((B:ℝ)*(-1/2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ δ := by
      rw [← Real.exp_log hδ, Real.exp_le_exp]
      rw [one_div, Real.log_inv] at hcount
      linarith

/-- A mean square error bound on one estimate implies exponential control
of the event that some median misses the interval. -/
theorem median_failure_bound (q : FinDist X) (f : X → ℝ) (t ε : ℝ)
    (hk : 0 < K) (hε : 0 < ε)
    (hv : 16 * q.expect (fun x => (f x - t)^2) ≤ ε^2) :
    q.probEvent (fun ω : Fin K → X => ¬ MediansWithin (fun j => f (ω j)) t ε) ≤
      (1/2:ℝ)^K := by
  let bad := fun x => ε < |f x - t|
  apply half_bad_bound q bad
  · have hr : 0 < ε^2 := by positivity
    apply le_of_mul_le_mul_right _ hr
    calc
      _ ≤ q.expect (fun x => (f x - t)^2) := by
        rw [Finset.sum_mul,Finset.sum_filter]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases h : bad x
        · rw [ite_eq_left h]
          apply mul_le_mul_of_nonneg_left _ (q.nonneg x)
          simpa only [sq_abs] using pow_le_pow_left₀ hε.le (show ε ≤ |f x - t| from h.le) 2
        · rw [ite_eq_right h]
          exact mul_nonneg (q.nonneg x) (sq_nonneg _)
      _ ≤ _ := by linarith
  · exact fun _ h => half_bad_of_median_failure hk h

/-- One shared sequence of independent records suffices for all the scores.
Scores on a given record do not need to be independent or unbiased. -/
theorem all_medians_confidence {M : ℕ} (q : FinDist X) (f : Fin M → X → ℝ) (t : Fin M → ℝ)
    (ε δ : ℝ) (hm : 0 < M) (hk : 0 < K) (hε : 0 < ε) (hδ : 0 < δ)
    (hv : ∀ i, 16 * q.expect (fun x => (f i x - t i)^2) ≤ ε^2)
    (hcount : 2 * Real.log (M / δ) ≤ K) :
    1 - δ ≤ q.probEvent (fun ω : Fin K → X =>
      ∀ i, MediansWithin (fun j => f i (ω j)) (t i) ε) := by
  let ok := fun i (ω : Fin K → X) => MediansWithin (fun j => f i (ω j)) (t i) ε
  let failure := fun i ω => ¬ ok i ω
  have hpos : (0:ℝ) < M := by positivity
  have htail : (1/2:ℝ)^K ≤ δ / M := by
    apply half_power_confidence (by positivity)
    rwa [one_div,inv_div]
  have he : q.probEvent (fun ω => ∃ i, failure i ω) ≤ δ := by
    refine (q.union_bound failure).trans ?_
    calc
      _ ≤ ∑ _ : Fin M, δ / M := Finset.sum_le_sum (fun i _ =>
        (median_failure_bound q (f i) (t i) ε hk hε (hv i)).trans htail)
      _ = δ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hpos.ne']
  have hsum : q.probEvent (fun ω => ∃ i, failure i ω) +
      q.probEvent (fun ω => ∀ i, ok i ω) = 1 := by
    rw [FinDist.probEvent,FinDist.probEvent,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl ?_) (q.sum_probOf K)
    intro ω _
    by_cases h : ∀ i, ok i ω
    · have hn : ¬ ∃ i, failure i ω := fun ⟨i,hi⟩ => hi (h i)
      rw [ite_eq_right hn,ite_eq_left h,zero_add]
    · have hn : ∃ i, failure i ω := not_forall.mp h
      rw [ite_eq_left hn,ite_eq_right h,add_zero]
  exact sub_le_iff_le_add.mpr (by rw [← hsum,add_comm]; exact add_le_add le_rfl he)

end Qatlib.Concepts.MonteCarloMean.FinDistBounds
