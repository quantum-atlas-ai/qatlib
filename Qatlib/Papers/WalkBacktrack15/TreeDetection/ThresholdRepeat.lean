/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Probability.Moments.SubGaussian

/-!
# Repeated phase readout for tree detection

The repetition step of [MontanaroBacktrack15], Algorithm 2 and Lemma 6, declares a mark at
the threshold `3K/8`. Independent readouts in `[0,1]` with means separated by
`1/4` and `1/2` suffice for the two error bounds. The hypotheses are the single-run
readout guarantees; this module treats their amplification.

[Fixed preprint](https://arxiv.org/pdf/1509.02374v2)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Qatlib.Papers.WalkBacktrack15.TreeDetection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The upper-tail Hoeffding bound at a distance of one eighth per readout from the mean. -/
private theorem readout_tail {K : ℕ} (X : Fin K → Ω → ℝ) (a : ℝ)
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hRange : ∀ i ω, X i ω ∈ Set.Icc a (a + 1)) :
    μ.real {ω | (K : ℝ) / 8 ≤ ∑ i, (X i ω - ∫ x, X i x ∂μ)} ≤
      Real.exp (-(K : ℝ) / 32) := by
  have hIndependent :
      iIndepFun (fun i ω ↦ X i ω - ∫ x, X i x ∂μ) μ :=
    hIndep.comp (fun i t ↦ t - ∫ x, X i x ∂μ) (fun _ ↦ by fun_prop)
  have hSubG (i : Fin K) :
      HasSubgaussianMGF (fun ω ↦ X i ω - ∫ x, X i x ∂μ) (1 / 4) μ := by
    have hWidth : a + 1 - a = 1 := by ring
    have hi := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hMeas i).aemeasurable
      (Filter.Eventually.of_forall (hRange i))
    norm_num [hWidth] at hi ⊢
    exact hi
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndependent
    (s := Finset.univ) (fun i _ ↦ hSubG i) (ε := (K : ℝ) / 8) (by positivity)
  convert h using 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hK : K = 0
  · simp [hK]
  · congr 1
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    push_cast
    field_simp [hK']
    ring

/-- If every zero-phase readout accepts with mean at most `1/4`, the probability of
crossing the detection threshold is at most `exp(-K/32)`. -/
theorem false_positive_le {K : ℕ} (X : Fin K → Ω → ℝ)
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hRange : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ i, (∫ x, X i x ∂μ) ≤ 1 / 4) :
    μ.real {ω | 3 * (K : ℝ) / 8 ≤ ∑ i, X i ω} ≤ Real.exp (-(K : ℝ) / 32) := by
  refine (measureReal_mono ?_).trans (readout_tail X 0 hIndep hMeas (by simpa using hRange))
  intro ω hω
  change 3 * (K : ℝ) / 8 ≤ ∑ i, X i ω at hω
  have hTotal : (∑ i : Fin K, ∫ x, X i x ∂μ) ≤ (K : ℝ) * (1 / 4) := by
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hMean i)
  change (K : ℝ) / 8 ≤ ∑ i, (X i ω - ∫ x, X i x ∂μ)
  rw [Finset.sum_sub_distrib]
  linarith

/-- If every zero-phase readout accepts with mean at least `1/2`, the probability of
falling strictly below the detection threshold is at most `exp(-K/32)`. -/
theorem false_negative_le {K : ℕ} (X : Fin K → Ω → ℝ)
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hRange : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ i, (1 / 2 : ℝ) ≤ ∫ x, X i x ∂μ) :
    μ.real {ω | (∑ i, X i ω) < 3 * (K : ℝ) / 8} ≤ Real.exp (-(K : ℝ) / 32) := by
  have hNeg : iIndepFun (fun i ω ↦ -X i ω) μ :=
    hIndep.comp (fun _ t ↦ -t) (fun _ ↦ by fun_prop)
  have hNegRange (i : Fin K) (ω : Ω) : -X i ω ∈ Set.Icc (-1 : ℝ) (-1 + 1) := by
    have hi := hRange i ω
    simp only [Set.mem_Icc] at hi ⊢
    constructor <;> linarith
  refine (measureReal_mono ?_).trans
    (readout_tail (fun i ω ↦ -X i ω) (-1) hNeg (fun i ↦ (hMeas i).neg) hNegRange)
  intro ω hω
  change (∑ i, X i ω) < 3 * (K : ℝ) / 8 at hω
  have hTotal : (K : ℝ) * (1 / 2) ≤ ∑ i : Fin K, ∫ x, X i x ∂μ := by
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hMean i)
  change (K : ℝ) / 8 ≤ ∑ i, (-X i ω - ∫ x, -X i x ∂μ)
  simp only [integral_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  linarith

/-- At least `32 log(1/δ)` readouts make the common bound at most `δ`. -/
theorem threshold_error_le_target {K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hK : 32 * Real.log (1 / δ) ≤ (K : ℝ)) :
    Real.exp (-(K : ℝ) / 32) ≤ δ := by
  rw [Real.log_div one_ne_zero hδ.ne', Real.log_one, zero_sub] at hK
  rw [← Real.exp_log hδ, Real.exp_le_exp]
  linarith

end Qatlib.Papers.WalkBacktrack15.TreeDetection
