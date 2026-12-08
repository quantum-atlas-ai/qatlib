/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Balanced threshold rounding on finite probability spaces

A median of a real score permits a threshold rule with zero mean. The rule returns the
conditional mean of a sign, with a possibly biased coin at equality. Its correlation with
the score is the mean absolute deviation from the median. A second- and fourth-moment
comparison supplies a quantitative lower bound on this deviation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace Qatlib.Concepts.CspApprox.PartitionGreedy

/-- Conditional mean of a sign which is positive above the threshold and negative below it.
At equality, a tie sign has mean `tie` and positive probability `(1 + tie) / 2`. -/
def centeredSign (center tie q : ℝ) : ℝ :=
  if center < q then 1 else if q < center then -1 else tie

/-- With a valid tie mean, threshold rounding gives a mean in the sign interval. -/
theorem abs_centered_sign_le_one {center tie q : ℝ} (h : |tie| ≤ 1) :
    |centeredSign center tie q| ≤ 1 := by
  unfold centeredSign
  split
  · norm_num
  · split
    · norm_num
    · exact h

/-- The conditional sign times the centered score is its absolute value, including at a tie. -/
theorem centered_sign_mul_sub (center tie q : ℝ) :
    centeredSign center tie q * (q - center) = |q - center| := by
  unfold centeredSign
  split_ifs with h₁ h₂
  · simp [abs_of_pos (sub_pos.mpr h₁)]
  · simp [abs_of_neg (sub_neg.mpr h₂)]
  · have : q = center := le_antisymm (le_of_not_gt h₁) (le_of_not_gt h₂)
    simp [this]

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- A median has at most half the probability mass strictly on either side. -/
def IsMedian (μ : Measure Ω) (q : Ω → ℝ) (t : ℝ) : Prop :=
  μ.real {ω | t < q ω} ≤ 1 / 2 ∧ μ.real {ω | q ω < t} ≤ 1 / 2

/-- Every real score on a finite probability space has a median among its values. -/
theorem exists_median (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Ω → ℝ) :
    ∃ t, IsMedian μ q t := by
  classical
  let values := Finset.univ.image q
  let upper := values.filter fun t => (1 : ℝ) / 2 ≤ μ.real {ω | q ω ≤ t}
  have hn := nonempty_of_isProbabilityMeasure μ
  have hv : values.Nonempty := ⟨q (Classical.choice hn), Finset.mem_image_of_mem q (Finset.mem_univ _)⟩
  have hu : upper.Nonempty := by
    refine ⟨values.max' hv, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
    have hset : {ω | q ω ≤ values.max' hv} = Set.univ := by
      ext ω
      exact ⟨fun _ => Set.mem_univ _, fun _ =>
        Finset.le_max' values _ (Finset.mem_image_of_mem q (Finset.mem_univ ω))⟩
    rw [hset, probReal_univ]
    norm_num
  let t := upper.min' hu
  have ht := (Finset.mem_filter.mp (Finset.min'_mem upper hu)).2
  refine ⟨t, ?_, ?_⟩
  · have hc : {ω | t < q ω} = {ω | q ω ≤ t}ᶜ := by ext ω; simp
    rw [hc, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    linarith
  · by_cases h : (values.filter fun s => s < t).Nonempty
    · let u := (values.filter fun s => s < t).max' h
      obtain ⟨huv, hut⟩ := Finset.mem_filter.mp
        (Finset.max'_mem (values.filter fun s => s < t) h)
      have hset : {ω | q ω < t} = {ω | q ω ≤ u} := by
        ext ω
        change q ω < t ↔ q ω ≤ u
        exact ⟨fun hω => Finset.le_max' _ _
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem q (Finset.mem_univ ω), hω⟩),
          fun hω => lt_of_le_of_lt hω hut⟩
      rw [hset]
      by_contra! hmass
      exact (not_lt_of_ge (Finset.min'_le upper u (Finset.mem_filter.mpr
        ⟨huv, hmass.le⟩))) hut
    · have hset : {ω | q ω < t} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun ω hω => h ?_
        exact ⟨q ω, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem q (Finset.mem_univ ω), hω⟩⟩
      simp [hset]

/-- A median admits a tie mean in the sign interval making the rounded sign balanced. -/
theorem exists_balanced_tie (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : Ω → ℝ) {t : ℝ} (ht : IsMedian μ q t) :
    ∃ tie : ℝ, |tie| ≤ 1 ∧ (∫ ω, centeredSign t tie (q ω) ∂μ) = 0 := by
  classical
  let L : Set Ω := {ω | q ω < t}
  let U : Set Ω := {ω | t < q ω}
  let E : Set Ω := {ω | q ω = t}
  have hLU : Disjoint L U := Set.disjoint_left.mpr fun ω h₁ h₂ =>
    lt_asymm (show q ω < t from h₁) (show t < q ω from h₂)
  have hE : E = (L ∪ U)ᶜ := by
    ext ω
    simp only [E, L, U, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or, not_lt]
    exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
  have hmass : μ.real E = 1 - (μ.real L + μ.real U) := by
    rw [hE, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
      measureReal_union hLU MeasurableSet.of_discrete]
  let tie := if μ.real E = 0 then 0 else (μ.real L - μ.real U) / μ.real E
  have he : 0 ≤ μ.real E := ENNReal.toReal_nonneg
  have hbal : μ.real E * tie = μ.real L - μ.real U := by
    by_cases hz : μ.real E = 0
    · rcases ht with ⟨hl, hu⟩
      change μ.real U ≤ _ at hl
      change μ.real L ≤ _ at hu
      rw [hz] at hmass
      rw [hz, zero_mul]
      linarith
    · simp [tie, hz, mul_div_cancel₀]
  refine ⟨tie, ?_, ?_⟩
  · by_cases hz : μ.real E = 0
    · simp [tie, hz]
    have hp := lt_of_le_of_ne he (Ne.symm hz)
    have ⟨hu, hl⟩ := ht
    change μ.real U ≤ _ at hu
    change μ.real L ≤ _ at hl
    dsimp only [tie]
    rw [ite_eq_right hz, abs_le]
    constructor
    · apply (le_div_iff₀ hp).mpr
      linarith
    · apply (div_le_iff₀ hp).mpr
      linarith
  · have heq : (fun ω => centeredSign t tie (q ω)) =
        fun ω => U.indicator (fun _ => (1 : ℝ)) ω -
          L.indicator (fun _ => (1 : ℝ)) ω + E.indicator (fun _ => tie) ω := by
      funext ω
      rcases lt_trichotomy (q ω) t with h | h | h
      · simp [centeredSign, U, L, E, h, not_lt_of_gt h, ne_of_lt h]
      · simp [centeredSign, U, L, E, h]
      · simp [centeredSign, U, L, E, h, not_lt_of_gt h, ne_of_gt h]
    rw [heq, integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite]
    simp only [integral_indicator MeasurableSet.of_discrete, setIntegral_const,
      smul_eq_mul, mul_one]
    linarith

/-- Mean-zero threshold rounding gains exactly the mean absolute deviation from the threshold. -/
theorem integral_centered_sign_mul (μ : Measure Ω) (q : Ω → ℝ) (t tie : ℝ)
    (h : (∫ ω, centeredSign t tie (q ω) ∂μ) = 0) [IsFiniteMeasure μ] :
    (∫ ω, centeredSign t tie (q ω) * q ω ∂μ) = ∫ ω, |q ω - t| ∂μ := by
  have heq (ω : Ω) : centeredSign t tie (q ω) * q ω =
      |q ω - t| + t * centeredSign t tie (q ω) := by
    rw [← centered_sign_mul_sub]
    ring
  simp_rw [heq, integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul, h, mul_zero, add_zero]

/-- At any center, a lower second moment and upper fourth moment at a common positive scale
give a lower bound on the mean absolute deviation. The factor `M` is independent of the score
when the same fourth-moment bound holds for an entire family. -/
theorem scale_div_le_integral_abs_of_moments (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) {s M : ℝ} (hs : 0 < s) (hM : 1 ≤ M)
    (h₂ : s ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ) (h₄ : (∫ ω, f ω ^ 4 ∂μ) ≤ M * s ^ 4) :
    s / (4 * M) ≤ ∫ ω, |f ω| ∂μ := by
  let L := 2 * M * s
  have hL : 0 < L := by dsimp [L]; positivity
  have hpoint (ω : Ω) : L ^ 2 * f ω ^ 2 ≤ L ^ 3 * |f ω| + f ω ^ 4 := by
    have hsq : |f ω| ^ 2 = f ω ^ 2 := sq_abs _
    by_cases h : |f ω| ≤ L
    · have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ L ^ 2 * |f ω| by positivity)
      rw [← hsq]
      nlinarith [show 0 ≤ f ω ^ 4 by positivity]
    · have habs := abs_nonneg (f ω)
      have hsq' := pow_le_pow_left₀ hL.le (le_of_not_ge h) 2
      have hmul := mul_le_mul_of_nonneg_right hsq' (sq_nonneg (f ω))
      rw [hsq] at hmul
      nlinarith [show 0 ≤ L ^ 3 * |f ω| by positivity]
  have hi := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpoint
  rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul] at hi
  have hb := mul_le_mul_of_nonneg_left h₂ (sq_nonneg L)
  have hm' : M * s ^ 4 ≤ L ^ 2 * s ^ 2 / 2 := by
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ M) (by linarith : 0 ≤ 2 * M - 1))
      (show 0 ≤ s ^ 4 by positivity)
    dsimp [L]
    nlinarith
  have hh : L ^ 2 * (s ^ 2 / 2) ≤ L ^ 2 * (L * (∫ ω, |f ω| ∂μ)) := by
    nlinarith only [hi, hb, hm', h₄, show L ^ 3 * (∫ ω, |f ω| ∂μ) =
      L ^ 2 * (L * (∫ ω, |f ω| ∂μ)) by ring]
  have hcancel := le_of_mul_le_mul_left hh (by positivity : 0 < L ^ 2)
  apply (div_le_iff₀ (by positivity : 0 < 4 * M)).mpr
  have := le_of_mul_le_mul_left
    (show s * s ≤ s * (4 * M * ∫ ω, |f ω| ∂μ) by dsimp [L] at hcancel; nlinarith) hs
  simpa [mul_comm] using this

end Qatlib.Concepts.CspApprox.PartitionGreedy
