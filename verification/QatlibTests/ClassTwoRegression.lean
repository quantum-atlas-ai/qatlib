/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.NilpotentGroups.ClassTwo
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.NilpotentGroups.ClassTwo

private abbrev V := ZMod 3 × ZMod 3

private def wedge : V →ₗ[ZMod 3] V →ₗ[ZMod 3] ZMod 3 :=
  LinearMap.mk₂ (ZMod 3) (fun x y => x.1 * y.2 - x.2 * y.1)
    (by intros; simp; ring) (by intros; simp [smul_eq_mul]; ring)
    (by intros; simp; ring) (by intros; simp [smul_eq_mul]; ring)

private def xAxis : Coordinates wedge := ⟨(1, 0), 0⟩

private def yAxis : Coordinates wedge := ⟨(0, 1), 0⟩

example : CentralCommutators (Coordinates wedge) := coordinates_central_commutators

example : xAxis * yAxis ≠ yAxis * xAxis := by
  intro h
  exact (by decide : (1 : ZMod 3) ≠ 2) (congrArg Coordinates.central h)

example (x : Coordinates wedge) : x ^ 3 = 1 := by
  apply pow_eq_one_of_zmod
  intro v
  change v.1 * v.2 - v.2 * v.1 = 0
  ring

example (x : Coordinates wedge) (j : (ZMod 3)ˣ) :
    (scaleEquiv j).symm (scaleEquiv j x) = x := MulEquiv.symm_apply_apply _ _
