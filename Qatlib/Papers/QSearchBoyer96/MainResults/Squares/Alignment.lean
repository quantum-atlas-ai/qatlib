/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Squares.Padding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# The square-root phase error of the padded counting experiment
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Squares

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive


/-- The register size differs from π times the padded square root by less
than an inverse square root, with the sign fixed by the choice of padding. -/
theorem aligned (N : ℕ) :
    (width N:ℝ)/sqrt (population N) ≤ pi ∧
      pi - (width N:ℝ)/sqrt (population N) ≤ pi/population N := by
  have hp := positive_size N
  let x := (width N:ℝ)/pi
  let y := sqrt (population N)
  have hx : 0 ≤ x := by unfold x;positivity
  have hy : 0 < y := by unfold y;positivity
  have hs : y^2 = population N := Real.sq_sqrt (by positivity)
  obtain ⟨hl,hu⟩ := population_bounds N
  change x^2 < _ at hl
  change _ ≤ x^2 + 1 at hu
  have hxy : x ≤ y := le_of_sq_le_sq (hl.le.trans_eq hs.symm) hy.le
  have he : pi*x = width N := by unfold x;field_simp
  have h₁ : (width N:ℝ) ≤ pi*y := by
    rw [← he]
    exact mul_le_mul_of_nonneg_left hxy Real.pi_pos.le
  have h₂ : (population N:ℝ) ≤ x*y+1 := by
    linarith only [hu,mul_le_mul_of_nonneg_left hxy hx]
  refine ⟨(div_le_iff₀ hy).mpr h₁,?_⟩
  change pi-(width N:ℝ)/y ≤ _
  rw [le_div_iff₀ (by positivity)]
  have ha : ((width N:ℝ)/y) * population N = width N*y := by
    rw [← hs];field_simp
  rw [sub_mul,ha,← he]
  linarith only [mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le]

/-- Sine is linear to within a cubic error at the origin. -/
theorem arc {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    u ≤ Real.arcsin u ∧ Real.arcsin u ≤ u + 2*u^3 := by
  have hl := Real.arcsin_nonneg.mpr hu
  have he := Real.sin_arcsin (by linarith) hv
  have hh := Real.mul_le_sin hl (Real.arcsin_le_pi_div_two _)
  rw [he,div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at hh
  have hb : Real.arcsin u ≤ 2*u := by
    linarith only [hh,mul_le_mul_of_nonneg_left Real.pi_lt_four.le hu]
  have ha := Real.sin_ge_sub_cube hl
  rw [he] at ha
  refine ⟨he.symm.trans_le (Real.sin_le hl),?_⟩
  linarith only [ha,pow_le_pow_left₀ hl hb 3,pow_nonneg hu 3]

end Qatlib.Papers.QSearchBoyer96.MainResults.Squares
