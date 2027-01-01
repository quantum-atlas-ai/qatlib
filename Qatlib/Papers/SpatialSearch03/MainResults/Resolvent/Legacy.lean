/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Dynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A four-site witness for the original coordinate graph

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


/-- In the original helper any change of the single coordinate is allowed. -/
theorem legacy_adjacent : (latticeGraph 1 4).Adj (fun _ => 0) (fun _ => 2) :=
  ⟨0,by decide,fun i h => (h (Subsingleton.elim i 0)).elim⟩

/-- The two opposite sites therefore have nonzero off-diagonal matrix entry. -/
theorem legacy_opposite :
    latticeLapC 1 4 (fun _ => 0) (fun _ => 2) = -1 := by
  have h : (fun _ : Fin 1 => (0 : Fin 4)) ≠ (fun _ => 2) :=
    fun h => (by decide : (0:Fin 4) ≠ 2) (congrFun h 0)
  rw [latticeLapC,SimpleGraph.lapMatrix,Matrix.sub_apply,SimpleGraph.degMatrix,
    diagonal_apply_ne _ h,SimpleGraph.adjMatrix_apply,ite_eq_left legacy_adjacent,zero_sub]

/-- Opposite sites have no nearest-neighbor coupling in the periodic operator. -/
theorem periodic_opposite :
    periodicLap 4 1 (fun _ => 0) (fun _ => 2) = 0 := by
  have h : (fun _ : Fin 1 => (0 : ZMod 4)) ≠ (fun _ => 2) :=
    fun h => (by decide : (0:ZMod 4) ≠ 2) (congrFun h 0)
  have hp : (fun _ => 0) + step 4 (0 : Fin 1) ≠ (fun _ => 2) := by
    intro he
    have hv := congrFun he 0
    simp only [Pi.add_apply,zero_add,step,Pi.single_eq_same] at hv
    exact (by decide : (1 : ZMod 4) ≠ 2) hv
  have hm : (fun _ => 0) - step 4 (0 : Fin 1) ≠ (fun _ => 2) := by
    intro he
    have hv := congrFun he 0
    simp only [Pi.sub_apply,zero_sub,step,Pi.single_eq_same] at hv
    exact (by decide : (-1 : ZMod 4) ≠ 2) hv
  rw [periodicLap,of_apply,Fin.sum_univ_one,ite_eq_right h,ite_eq_right hp,ite_eq_right hm]
  simp

theorem incompatible_operators :
    latticeLapC 1 4 (fun _ => 0) (fun _ => 2) ≠
      periodicLap 4 1 (fun _ => 0) (fun _ => 2) := by
  rw [legacy_opposite,periodic_opposite]
  norm_num

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
