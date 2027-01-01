/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideSwitch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact cancellation of padding in a pair of signed words

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
open Qatlib.Papers.LindbladSim16.MainResults.Native (sign)
open Padding
variable {D n d b l m : ℕ} {A : Operator D} {γ : ℝ}


namespace TwoSides

/-- The two opposite signs cancel everywhere except enabled forward edges.
This statement only needs the two local port functions. -/
theorem signed_edge (P : Plane D) (U : Ports D) (v : Fin D ≃ Reg n)
    (c : Shade n) (i j : Fin D) :
    (∑ r : Bool, (1/2:ℂ) • P.word U v c r) i j =
      if Edge U v c i j then P.matrix i j else 0 := by
  simp only [Fintype.sum_bool,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Plane.word,SparseLists.matrix,Matrix.of_apply,edge_iff]
  by_cases hp : permutation U v c i = j
  · simp only [hp,ite_true,and_true]
    by_cases hf : Front U v c i
    · have hj : atLine U.row i = j := (Edge.forward hf).symm.trans hp
      by_cases hb : P.enabled i j
      · simp only [Plane.flag,hf,hj,hb,and_self,ite_true,Plane.matrix,Matrix.of_apply]
        ring
      · simp [Plane.flag,hf,hj,hb,Plane.matrix,sign]
    · simp [Plane.flag,hf,sign]
  · simp [hp]

/-- The signed sum has no coupling between sectors and no action on the other sector. -/
theorem paired (v : Fin D ≃ Reg n) (U : Ports D) (P : Plane D)
    (a c : Fin 2) (i j : Fin D) :
    (∑ r : Bool, (1/2:ℂ) • word v U P r) (address a i) (address c j) =
      if (a = 0 ∧ c = 0) ∧ U.row i = some j ∧ U.col j = some i then P.matrix i j else 0 := by
  simp only [word,←Matrix.smul_mul,←Finset.sum_mul]
  rw [switch_column,switch_address,signed_edge,oriented]
  have he : (1:Fin 2) - c = 1 ↔ c = 0 := by fin_cases c <;> decide
  simp only [he,Plane.matrix,Matrix.of_apply,paint,base_address]

/-- Summing d² classes suffices at every system width. -/
theorem recover (v : Fin D ≃ Reg n) (R : Slots d A) (P : Plane D)
    (hz : ∀ i j, A i j = 0 → P.enabled i j = false) :
    ∑ k : Fin d × Fin d, ∑ r : Bool, (1/2:ℂ) • word v (ports R k) P r =
      sector 0 P.matrix := by
  ext x y
  obtain ⟨a,i,rfl⟩ := address_surjective x
  obtain ⟨c,j,rfl⟩ := address_surjective y
  rw [Matrix.sum_apply,entry_sector]
  simp only [paired,reciprocal]
  by_cases ha : A i j = 0
  · simp [ha,Plane.matrix,hz i j ha]
  by_cases h : a = 0 ∧ c = 0
  · simp [h,ha]
  · simp [h]

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
