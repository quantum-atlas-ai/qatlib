/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.LeftTail
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.MidTail
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.RightTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separation tests for the other two branches of the quartic

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Spectrum

open Matrix CubicSpectrum
variable {n γ x z s t : ℝ}

/-- Strict signs at three fixed energies leave the upper levels in two
intervals disjoint from the low pair. -/
theorem upper_signs (hz : 0 < z) (hb : z ≤ 1/20) :
    0 < scaled z (-5/6) ∧ scaled z (-1/2) < 0 ∧ 0 < scaled z 0 := by
  have he : |z| ≤ 1/20 := by rwa [abs_of_pos hz]
  have hq := pow_le_pow_left₀ hz.le hb 2
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp (left_bound he)).1 (sq_nonneg z)
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp (middle_bound he)).2 (sq_nonneg z)
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp (right_bound he)).1 (sq_nonneg z)
  rw [left_expansion,middle_expansion,right_expansion]
  refine ⟨?_,?_,?_⟩ <;> linarith only [hq,ha,hm,hu]

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
