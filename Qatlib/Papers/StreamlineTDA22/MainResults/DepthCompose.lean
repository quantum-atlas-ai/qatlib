/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Depth composition for normalized projector-rank estimation

[StreamlineTDA22], Appendix D, Eq. (64) multiplies the number of estimator
iterations by the sum of the state-preparation and projector costs. The
state-preparation term carries the density overhead `√(D/s)`. For a known
rank upper bound `B`, the estimator's precision cost carries `√(s B)/Δ`.
The two density factors cancel in the preparation term alone.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- Counts and serial depths of the two subroutines in one estimator circuit
repetition. Each call count multiplies only the depth of its own subroutine. -/
structure SerialDepth where
  /-- Number of estimator iterations. -/
  iterations : ℕ
  /-- State-preparation calls per estimator iteration. -/
  preparation : ℕ
  /-- Projector-filter calls per estimator iteration. -/
  filtering : ℕ
  /-- Serial depth of a single preparation call. -/
  preparationDepth : ℕ
  /-- Serial depth of a single filter call. -/
  filteringDepth : ℕ

/-- Serial depth for one repeated circuit evaluation, before confidence amplification. -/
def SerialDepth.total (schedule : SerialDepth) : ℕ :=
  schedule.iterations *
    (schedule.preparation * schedule.preparationDepth + schedule.filtering * schedule.filteringDepth)

/-- The part of the estimator precision cost coming from the number of simplices
cancels the reciprocal density factor in the state preparation. -/
theorem density_cancel {D s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B) :
    Real.sqrt (s * B) * Real.sqrt (D / s) = Real.sqrt (D * B) := by
  rw [← Real.sqrt_mul (mul_nonneg hs.le hB)]
  congr 1
  field_simp

/-- Conditional finite form of the Appendix D depth composition. The three call
bounds are stated on their respective physical subroutines, and the sparse
preparation term and the filter-normalization term remain separate. -/
theorem serial_depth_bound (schedule : SerialDepth) {D s B δ α g h : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hδ : 0 < δ)
    (_hα : 0 ≤ α) (_hg : 0 < g) (_hh : 0 < h)
    (hi : (schedule.iterations : ℝ) ≤ Real.sqrt (s * B) / δ)
    (hp : (schedule.preparation : ℝ) ≤ Real.sqrt (D / s))
    (hf : (schedule.filtering : ℝ) ≤ α / (g * Real.sqrt h)) :
    (schedule.total : ℝ) ≤
      Real.sqrt (D * B) / δ * (schedule.preparationDepth : ℝ) +
        (Real.sqrt (s * B) / δ) * (α / (g * Real.sqrt h)) * (schedule.filteringDepth : ℝ) := by
  calc
    (schedule.total : ℝ) =
        (schedule.iterations : ℝ) *
          ((schedule.preparation : ℝ) * (schedule.preparationDepth : ℝ) +
            (schedule.filtering : ℝ) * (schedule.filteringDepth : ℝ)) := by
      simp [SerialDepth.total]
    _ ≤ (Real.sqrt (s * B) / δ) *
          (Real.sqrt (D / s) * (schedule.preparationDepth : ℝ) +
            (α / (g * Real.sqrt h)) * (schedule.filteringDepth : ℝ)) := by
      apply mul_le_mul hi (add_le_add (mul_le_mul_of_nonneg_right hp (by positivity))
        (mul_le_mul_of_nonneg_right hf (by positivity))) (by positivity)
        (div_nonneg (Real.sqrt_nonneg _) hδ.le)
    _ = _ := by
      have hcancel : (Real.sqrt (s * B) / δ) * Real.sqrt (D / s) =
          Real.sqrt (D * B) / δ := by
        calc
          (Real.sqrt (s * B) / δ) * Real.sqrt (D / s) =
              (Real.sqrt (s * B) * Real.sqrt (D / s)) / δ := by ring
          _ = Real.sqrt (D * B) / δ := by rw [density_cancel (D := D) hs hB]
      rw [mul_add, ← mul_assoc, hcancel, ← mul_assoc]

/-- The density-independent bound used for the dense expression in Appendix D.
The simplex count `s` cannot exceed the number `D` of all candidate simplices,
and a filter factor at least one absorbs the preparation-depth contribution. -/
theorem dense_depth_bound (schedule : SerialDepth) {D s B δ α g h : ℝ}
    (hs : 0 < s) (hsD : s ≤ D) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hα : 0 ≤ α) (hg : 0 < g) (hh : 0 < h)
    (hfactor : 1 ≤ α / (g * Real.sqrt h))
    (hi : (schedule.iterations : ℝ) ≤ Real.sqrt (s * B) / δ)
    (hp : (schedule.preparation : ℝ) ≤ Real.sqrt (D / s))
    (hf : (schedule.filtering : ℝ) ≤ α / (g * Real.sqrt h)) :
    (schedule.total : ℝ) ≤
      (Real.sqrt (D * B) / δ) * (α / (g * Real.sqrt h)) *
        ((schedule.preparationDepth : ℝ) + (schedule.filteringDepth : ℝ)) := by
  have root_bound : Real.sqrt (s * B) ≤ Real.sqrt (D * B) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hsD hB)
  have scale_nonneg : 0 ≤ Real.sqrt (D * B) / δ :=
    div_nonneg (Real.sqrt_nonneg _) hδ.le
  have prep_bound : (Real.sqrt (D * B) / δ) ≤
      (Real.sqrt (D * B) / δ) * (α / (g * Real.sqrt h)) :=
    le_mul_of_one_le_right scale_nonneg hfactor
  have filter_bound : (Real.sqrt (s * B) / δ) * (α / (g * Real.sqrt h)) ≤
      (Real.sqrt (D * B) / δ) * (α / (g * Real.sqrt h)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right root_bound hδ.le)
      (zero_le_one.trans hfactor)
  calc
    (schedule.total : ℝ) ≤
        Real.sqrt (D * B) / δ * (schedule.preparationDepth : ℝ) +
          (Real.sqrt (s * B) / δ) * (α / (g * Real.sqrt h)) * (schedule.filteringDepth : ℝ) :=
      serial_depth_bound schedule hs hB hδ hα hg hh hi hp hf
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right prep_bound (by positivity))
        (mul_le_mul_of_nonneg_right filter_bound (by positivity))

end Qatlib.Papers.StreamlineTDA22.MainResults
