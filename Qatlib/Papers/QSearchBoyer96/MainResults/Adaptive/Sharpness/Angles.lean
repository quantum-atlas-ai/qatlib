/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Exact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An attained error above the simplified Section 5 radius: angle certificates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Sharpness

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}


/-- The observation driving the adaptive precision. -/
theorem first_sine : Real.sin (pi*36/16384) ∈ Set.Ioo (0.0069:ℝ) 0.00691 := by
  have hx : pi*36/16384 < 0.00691 := by linarith [Real.pi_lt_d6]
  have hl := Real.sin_gt_sub_cube (by positivity : 0 < pi*36/16384)
  have hp : (pi*36/16384)^3 < 0.00691^3 := by gcongr
  exact ⟨by linarith only [hl,hp,Real.pi_gt_d6],(Real.sin_le (by positivity)).trans_lt hx⟩

/-- The second observed sine is small enough to force an underestimate
by more than 0.45. -/
theorem last_sine : Real.sin (pi*295/131072) ∈ Set.Ioo (0:ℝ) 0.007070694 := by
  have hx : pi*295/131072 < 0.007070694 := by linarith [Real.pi_lt_d6]
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]),
    (Real.sin_le (by positivity)).trans_lt hx⟩

/-- The true phase is below the next bin even after allowing for the cubic
remainder in the sine function. -/
theorem next_sine : 0.00709459 < Real.sin (pi*296/131072) := by
  have hx : pi*296/131072 < 0.0071 := by linarith [Real.pi_lt_d6]
  have hl := Real.sin_gt_sub_cube (by positivity : 0 < pi*296/131072)
  have hp : (pi*296/131072)^3 < 0.0071^3 := by gcongr
  linarith only [hl,hp,Real.pi_gt_d6]

/-- Both labels used below are genuine lower neighbours of the true
positive frequency, with neither frequency integral. -/
theorem bins : 295/131072 < phase 1331133 67 ∧ phase 1331133 67 < 296/131072 := by
  let a := sqrt ((67:ℝ)/1331133)
  have h : a^2 = 67/1331133 := Real.sq_sqrt (by norm_num)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hl : pi*295/131072 < Real.arcsin a := by
    rw [Real.lt_arcsin_iff_sin_lt' (by constructor <;> linarith [Real.pi_pos])]
    exact last_sine.2.trans (by nlinarith only [ha,h])
  have hu : Real.arcsin a < pi*296/131072 := by
    rw [Real.arcsin_lt_iff_lt_sin' (by constructor <;> linarith [Real.pi_pos])]
    exact lt_trans (by nlinarith only [ha,h]) next_sine
  unfold phase
  norm_num only [Nat.cast_ofNat]
  rw [lt_div_iff₀ Real.pi_pos,div_lt_iff₀ Real.pi_pos]
  constructor <;> linarith only [hl,hu]

/-- The simplified error envelope for t=67, c=14 is below 0.45. -/
theorem simplified : 2*pi/14 + pi^2/(14^2*67) < 0.45 := by
  have h : pi^2 < 3.141593^2 := by gcongr;exact Real.pi_lt_d6
  linarith only [h,Real.pi_lt_d6]

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Sharpness
