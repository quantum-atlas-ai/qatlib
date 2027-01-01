/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Core

@[expose] public section

/-!
# Exact reduction to a quadratic form in the second mixer angle

Terms with one flipped endpoint acquire a phase at the central bond.
The two mixed contributions agree by interchange of the two arms.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

namespace Transfer

open Definitions
open Message (spin middle left right)
open scoped ComplexConjugate

variable (β γ : Fin 2 → ℝ)

/-- Contract a specified root observable with its two outgoing branches. -/
def effective (F : Index → ℂ) (a : Index) := endpoint β γ a F

/-- The central two-spin readout after the branch reductions. -/
def coupled (A B : Index → ℂ) :=
  core (γ 0) (effective β γ A) (effective β γ B)

private theorem symmetric (A B : Index → ℂ) :
    coupled β γ A B = coupled β γ B A := core_symm _ _ _

/-- The diagonal and off-diagonal components give six terms before
using the symmetry of the initial two-spin expectation. -/
theorem expanded :
    let c := (Real.cos (2*β 1) : ℂ)
    let s := (Real.sin (2*β 1) : ℂ)
    correlation β γ =
      c^2 * coupled β γ z z + s^2 * coupled β γ y y +
      c*s * Real.cos (γ 1) * (coupled β γ z y + coupled β γ y z) -
      c*s * Real.sin (γ 1) * (coupled β γ one x + coupled β γ x one) := by
  rw [root_formula]
  simp only [coupled,core,effective,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [lastBond,channel]
  simp only [root_one,root_x,root_y,root_z]
  ring

/-- The final spin product is the quadratic form of a real symmetric
two-by-two matrix in the cosine and sine of twice the last mixer angle. -/
theorem quadratic :
    let c := (Real.cos (2*β 1) : ℂ)
    let s := (Real.sin (2*β 1) : ℂ)
    correlation β γ =
      coupled β γ z z * c^2 +
      2 * (Real.cos (γ 1) * coupled β γ z y - Real.sin (γ 1) * coupled β γ one x) * c*s +
      coupled β γ y y * s^2 := by
  rw [expanded,symmetric β γ y z,symmetric β γ x one]
  ring

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
