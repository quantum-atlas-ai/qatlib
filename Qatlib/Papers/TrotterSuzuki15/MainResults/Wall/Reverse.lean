/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The second active pulse and its individual invariant core
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}
variable {U V : ℝ → Gate Ambient}

/-- The second physical pulse realizes −∂+ix on the dense
Lie domain. Its strong derivative is taken in the full norm. -/
theorem left_realizes (hd : 0 < δ) : Realizes (backward δ) (left hd) := by
  have hr := right_realizes δ
  refine ⟨?_,?_,?_,?_⟩
  · intro z
    exact (wrap hd).continuous.comp ((hr.1 ((wrap hd).symm z)).comp continuous_neg)
  · intro z
    rw [left_apply,neg_zero,hr.2.1,LinearIsometryEquiv.apply_symm_apply]
  · intro s t z
    rw [left_apply,left_apply,left_apply,LinearIsometryEquiv.symm_apply_apply,neg_add,
      hr.2.2.1]
  intro w
  let L := (wrap hd).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  let v := twist δ (-1) w
  have hx : HasDerivAt (fun s => right (-s) (v.val : Ambient))
      ((-diff v.val : Packet) : Ambient) 0 := by
    simpa only [Flow.scale,neg_one_mul,neg_one_smul,LinearMap.neg_apply,drift,right] using!
      (drift.scale (-1)).generated.origin v.val
  have hy := L.hasFDerivAt.comp_hasDerivAt _ hx
  change HasDerivAt (fun s => wrap hd (right (-s) (v.val : Ambient)))
    (wrap hd ((-diff v.val : Packet) : Ambient)) 0 at hy
  simp only [left_apply,unwrap_test]
  unfold v at hy
  rw [connection,wrap_test,show twist δ 1 (twist δ (-1) (backward δ w)) = backward δ w by
    simpa using twist_cancel (-1) (backward δ w)] at hy
  exact hy

/-- Agreement with a conjugated translation on the entire
natural transported packet core fixes the physical group uniquely.
This core condition is stronger than its restriction to the common
algebraic domain. -/
def ReverseExtension (hd : 0 < δ) (U : ℝ → Gate Ambient) :=
  Generated (drift.scale (-1)).gen (fun t => ((wrap hd).trans (U t)).trans (wrap hd).symm)

/-- The specified reverse group satisfies the full transported
core prescription. -/
theorem reverse_full (hd : 0 < δ) : ReverseExtension hd (left hd) := by
  unfold ReverseExtension
  have he : (fun t => ((wrap hd).trans (left hd t)).trans (wrap hd).symm) =
      fun t => extend ((drift.scale (-1)).act t) := by
    funext t
    apply LinearIsometryEquiv.ext
    intro z
    simp only [LinearIsometryEquiv.trans_apply,left_apply,LinearIsometryEquiv.symm_apply_apply,
      Flow.scale,neg_one_mul]
    rfl
  rw [he]
  exact (drift.scale (-1)).generated

/-- No different ambient group obeys the same full prescription. -/
theorem ReverseExtension.unique (hd : 0 < δ) (h : ReverseExtension hd U) : U = left hd := by
  have he := (Generated.unique h).trans (Generated.unique (reverse_full hd)).symm
  funext t
  apply LinearIsometryEquiv.ext
  intro z
  have hx := congrArg (fun G : Gate Ambient => G ((wrap hd).symm z)) (congrFun he t)
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply] at hx
  exact (wrap hd).symm.injective hx

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
