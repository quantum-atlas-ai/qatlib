/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.HeterogeneousBlockMedian
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.MedianConfidence
import Mathlib.Tactic

/-!
# Confidence for sorted medians of independent batch means

[HelsenWalter2023], p. 2, and [ZhouLiuMulti23], Appendix B, use different
variance budgets and batch counts. All events below use the product law on
the actual batches. Scores for different observables can use the same data.
-/

@[expose] public section
namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical BigOperators

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Failure mass for any event on independent batches of independent records. -/
noncomputable def batchMass (p : FinDist X) {B L : ℕ}
    (E : (Fin B → Fin L → X) → Prop) : ℝ :=
  (independentSampleLaw (fun _ : Fin L => p)).probEvent E

/-- A zero-variance payoff is constant on the support, so every supported
nonempty median tape returns the mean even at zero tolerance. -/
theorem zero_variance_median (p : FinDist X) (f : X → ℝ) {B L : ℕ}
    (hL : 0<L) (hB : 0<B) (hv : p.variance f = 0) :
    batchMass p (fun ω : Fin B → Fin L → X => 0 < |p.medianOfMeans f ω-p.expect f|) = 0 := by
  let q := independentSampleLaw (fun _ : Fin L => p)
  have support (x : X) (hx : p.prob x ≠ 0) : f x = p.expect f := by
    have term := Finset.single_le_sum (f := fun y => p.prob y * (f y-p.expect f)^2)
      (fun y _ => mul_nonneg (p.nonneg y) (sq_nonneg _)) (Finset.mem_univ x)
    change _ ≤ p.variance f at term
    rw [hv] at term
    rcases (mul_eq_zero.mp (le_antisymm term (mul_nonneg (p.nonneg x) (sq_nonneg _)))) with h|h
    · exact (hx h).elim
    · nlinarith
  change q.probEvent _ = 0
  unfold FinDist.probEvent
  apply Finset.sum_eq_zero
  intro ω hω
  by_contra hn
  have blocks : ∀ j, q.prob (ω j) ≠ 0 := fun j =>
    (Finset.prod_ne_zero_iff.mp hn) j (Finset.mem_univ j)
  have inputs (j : Fin B) (i : Fin L) : p.prob (ω j i) ≠ 0 := by
    have hb : (∏ k, p.prob (ω j k)) ≠ 0 := blocks j
    exact (Finset.prod_ne_zero_iff.mp hb) i (Finset.mem_univ i)
  have each (j : Fin B) : FinDist.avg f (ω j) = p.expect f := by
    simp only [FinDist.avg, fun i => support (ω j i) (inputs j i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp : (L:ℝ) ≠ 0 := by positivity
    field_simp
  have many := p.medianOfMeans_bad_imp_many_bad f hB (p.expect f) 0 ω (Finset.mem_filter.mp hω).2
  simp only [each, sub_self, abs_zero, lt_irrefl, Finset.filter_false, Finset.card_empty] at many
  omega

/-- The quarter-failure bound gives exponential decay at the rate used for
eight times the logarithmic confidence in the random-circuit estimator. -/
theorem quarter_median_confidence (p : FinDist X) (f : X → ℝ) {B L : ℕ}
    (hL : 0 < L) (hB : 0 < B) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hcount : 8 * Real.log (1/δ) ≤ B)
    (hvar : 4*p.variance f ≤ (L:ℝ)*ε^2) :
    batchMass p (fun ω : Fin B → Fin L → X => ε < |p.medianOfMeans f ω - p.expect f|) ≤ δ := by
  have h := p.median_of_means_concentration f hL hB ε hε hvar
  change _ ≤ δ
  refine h.trans ?_
  have hp : (3:ℝ)^(B/2) ≤ (7/4:ℝ)^B := calc
    _ ≤ ((7/4:ℝ)^2)^(B/2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (7/4:ℝ)^(2*(B/2)) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (7/4:ℝ)^B / 2^B := div_le_div_of_nonneg_right hp (by positivity)
    _ = (7/8:ℝ)^B := by rw [← div_pow]; norm_num
    _ ≤ (Real.exp (-1/8))^B := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1/8:ℝ)]) _
    _ = Real.exp ((B:ℝ)*(-1/8)) := (Real.exp_nat_mul _ _).symm
    _ ≤ δ := by
      rw [← Real.exp_log hδ, Real.exp_le_exp]
      rw [one_div, Real.log_inv] at hcount
      linarith

/-- With a logarithmic batch count, the square root of four times
the variance per independent group in a batch controls the actual median. -/
theorem variance_radius_confidence (p : FinDist X) (f : X → ℝ) {B L : ℕ} (hb : 0<B)
    (hl : 0<L) (δ : ℝ) (hp : 0<δ) (hc : 8*Real.log (1/δ) ≤ B) :
    batchMass p (fun ω : Fin B → Fin L → X =>
      Real.sqrt (4*p.variance f/(L:ℝ)) < |p.medianOfMeans f ω-p.expect f|) ≤ δ := by
  have vn : 0 ≤ p.variance f := Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (sq_nonneg _)
  by_cases hv : p.variance f = 0
  · simp only [hv, mul_zero, zero_div, Real.sqrt_zero, zero_variance_median p f hl hb hv]
    exact hp.le
  · have vr : 0<4*p.variance f/(L:ℝ) :=
      div_pos (mul_pos (by norm_num) (lt_of_le_of_ne vn (Ne.symm hv))) (by positivity)
    apply quarter_median_confidence p f hl hb _ δ (Real.sqrt_pos.2 vr) hp hc
    rw [Real.sq_sqrt vr.le]
    field_simp
    norm_num

/-- A block failure probability of at most 1/16 yields failure mass at most
2⁻ᴮ for the sorted median, for even as well as odd numbers of batches. -/
theorem small_variance_median (p : FinDist X) (f : X → ℝ) {B L : ℕ}
    (hL : 0 < L) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε)
    (hv : 16*p.variance f ≤ (L:ℝ)*ε^2) :
    batchMass p (fun ω : Fin B → Fin L → X => ε < |p.medianOfMeans f ω - p.expect f|) ≤ (1/2:ℝ)^B := by
  let q := independentSampleLaw (fun _ : Fin L => p)
  let bad := fun y : Fin L → X => ε < |FinDist.avg f y - p.expect f|
  have hc : p.probEvent bad ≤ 1/16 := (p.chebyshev_avg f hL ε hε).trans (by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ)<L*ε^2) (by norm_num)]
    linarith)
  apply half_bad_bound q bad hc (fun ω => ε < |p.medianOfMeans f ω - p.expect f|)
  intro ω h
  have hn := p.medianOfMeans_bad_imp_many_bad f hB (p.expect f) ε ω h
  dsimp only [bad]
  omega

end Qatlib.Concepts.MonteCarloMean.FinDistBounds
