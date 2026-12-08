/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.BoolHidShift11.InputModel.BHSPModel.SourceBHSP

@[expose] public section

/-! The zero direction in [GavinskyRoettelerRoland2011], Definition 2. -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.BoolHidShift11.InputModel.BHSPModel

namespace Qatlib.Papers.BoolHidShift11.ShiftSample

/-- The literal minimum over all shifts in Definition 2 is zero for
every function, including an aperiodic Boolean function. -/
theorem source_all_shift_influence_zero {n : ℕ} (F : Reg n → ℝ) :
    IsGLB (Set.range (influence F)) 0 := by
  constructor
  · rintro _ ⟨w, rfl⟩
    unfold influence uniformWeight
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro x _
    split <;> norm_num
  · intro b hb
    have hzero : influence F (ZeroStr n) = 0 := by simp [influence]
    exact hzero ▸ hb (Set.mem_range_self (ZeroStr n))

end Qatlib.Papers.BoolHidShift11.ShiftSample
