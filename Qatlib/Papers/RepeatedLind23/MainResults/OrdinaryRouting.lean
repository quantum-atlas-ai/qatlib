/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DirectExpansion

@[expose] public section

/-!
# A single uncontrolled SELECT with a temporary clean label

The middle signal bit controls the routing, leaving the oracle itself
unconditional. In the inactive branch its label is the reference value
and the original label is in the temporary register.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Ordinary

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.RepeatedLind23.MainResults.Signal

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
open Qatlib.Concepts.BlockEncoding.EncodingCore

/-- An additional label placed before all signal registers. -/
abbrev Space (J I : Type) := J × Host (J × I)

/-- Exchange the active and reference labels only on the inactive branch. -/
def route : Space J I → Space J I
  | (k,a,true,c,j,i) => (k,a,true,c,j,i)
  | (k,a,false,c,j,i) => (j,a,false,c,k,i)

omit [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] in
/-- A second application restores both labels. -/
theorem route_involution : Function.Involutive (route (J := J) (I := I)) := by
  rintro ⟨k,a,b,c,j,i⟩
  cases b <;> rfl

/-- The routing gate is independent of the selected matrices. -/
def exchange (J I : Type) [DecidableEq J] [DecidableEq I] : Matrix (Space J I) (Space J I) ℂ :=
  permMatrix route

/-- The routing gate is a reversible permutation. -/
theorem exchange_unitary : exchange J I ∈ Matrix.unitaryGroup _ ℂ :=
  permMatrix_unitary route_involution

/-- One ordinary use on the label and data, with all other registers idle. -/
def bare (J : Type) [DecidableEq J] {H : Type} (V : Matrix H H ℂ) : Matrix (J × Host H) (J × Host H) ℂ :=
  parallelOracle (parallelOracle (parallelOracle (parallelOracle V)))

/-- Initialize a temporary register to the reference value. -/
def blank (z : J) (H : Type) [DecidableEq H] : Matrix (J × H) H ℂ := prepareLift (Ket z)

/-- A matrix acting differently on the two branches of the middle signal bit. -/
def either {H : Type} (U V : Matrix H H ℂ) : Matrix (Host H) (Host H) ℂ :=
  parallelOracle (select (fun b : Bool => parallelOracle (if b then U else V)))

omit [Fintype I] [DecidableEq I] in
/-- Multiplying by the initial embedding on the right selects the specified column. -/
theorem take_column {H K : Type} [Fintype H] [DecidableEq H]
    (M : Matrix K (J × H) ℂ) (z : J) (x : K) (y : H) :
    (M * blank z H) x y = M x (z,y) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,blank,prepareLift,Qatlib.Foundations.PureStateMath.Ket,mul_ite]

omit [Fintype J] [Fintype I] [DecidableEq I] in
/-- The initial embedding on the left places a column in the clean subspace. -/
theorem put_column {H K : Type} [Fintype H] [DecidableEq H]
    (z : J) (M : Matrix H K ℂ) (k : J) (x : H) (y : K) :
    (blank z H * M) (k,x) y = if k = z then M x y else 0 := by
  simp [Matrix.mul_apply,blank,prepareLift,Qatlib.Foundations.PureStateMath.Ket,ite_mul]

private theorem exchange_entry (M : Matrix (Space J I) (Space J I) ℂ) (x y : Space J I) :
    (exchange J I * M * exchange J I) x y = M (route x) (route y) := by
  have h : (exchange J I)ᴴ = exchange J I := permMatrix_conjTranspose route_involution
  nth_rw 1 [← h]
  simp [exchange,permMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_ite,ite_mul]

/-- A routed ordinary SELECT is the desired action on the active branch and
the known reference action on the other branch. The temporary label is clean. -/
theorem routed (U : J → Matrix I I ℂ) (z : J) :
    exchange J I * bare J (select U) * exchange J I * blank z (Host (J × I)) =
      blank z (Host (J × I)) * either (select U) (parallelOracle (J := J) (U z)) := by
  ext ⟨k,a,b,c,j,i⟩ ⟨a',b',c',j',i'⟩
  rw [take_column,exchange_entry,put_column]
  cases b <;> cases b' <;> by_cases hk : k = z <;> by_cases hj : j = j' <;>
    simp [route,bare,either,parallelOracle,select,hk,hj]

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
