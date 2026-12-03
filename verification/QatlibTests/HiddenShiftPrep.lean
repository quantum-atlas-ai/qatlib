/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation

/-! Independent consumers for the physical states in fixed preprint equations (1)–(3). -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.HiddenShiftPrep

open Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation
open Qatlib.Foundations.QueryWordCore.Circuit (QueryCount)

/-- A value query preserves coherence within a shifted fibre and removes it across fibres. -/
theorem two_fibres :
    oracleDensity (offset (M := 2) (1 : ZMod 2)) (0, 0) (1, 1) = 1 / 4 ∧
      oracleDensity (offset (M := 2) (1 : ZMod 2)) (0, 0) (1, 0) = 0 := by
  have h : oracleDensity (offset (M := 2) (1 : ZMod 2)) = shiftDensity (M := 2) (1 : ZMod 2) :=
    oracleDensity_eq 1 id Function.injective_id
  rw [h, shiftDensity_apply, shiftDensity_apply]
  have same : offset (1 : ZMod 2) ((0, 0) : Address 2 2) =
      offset 1 ((1, 1) : Address 2 2) := by decide
  have different : offset (1 : ZMod 2) ((0, 0) : Address 2 2) ≠
      offset 1 ((1, 0) : Address 2 2) := by decide
  rw [ite_eq_left same, ite_eq_right different]
  constructor
  · norm_num
  · rfl

/-- Two independent physical copies incur exactly two calls of the value oracle. -/
theorem two_queries :
    (((batch (M := 2) (N := 2) (A := ZMod 2) 2).map QueryCount).sum) = 2 :=
  (prepare_copies (M := 2) (1 : ZMod 2) id Function.injective_id 2
    (fun _ => (0, 0)) (fun _ => (1, 1))).2

end QatlibTests.HiddenShiftPrep
