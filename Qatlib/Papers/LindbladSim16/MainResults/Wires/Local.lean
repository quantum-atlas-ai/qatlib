/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Transform

@[expose] public section

/-!
# A reversible cell for any binary truth table
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Wires

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native

variable {I J K : Type} {a b c g h k n s t : ℕ}

/-- Write the truth table of two bits into a third by XOR. -/
def cell (f : Bool → Bool → Bool) (x : Reg 3) : Reg 3 :=
  Function.update x 2 (x 2 ^^ f (x 0) (x 1))

theorem involutive (f : Bool → Bool → Bool) : Function.Involutive (cell f) := by
  intro x
  funext i
  fin_cases i <;> simp [cell,Function.update]

/-- An explicit constant price from the existing three-qubit compiler. -/
def cellPrice := denseCost 3

theorem routed_cell (w : Fin 3 ↪ Fin n) (f : Bool → Bool → Bool) :
    ∃ gs : List (ReflectionGate n), reflectionLegal gs ∧ gs.length ≤ cellPrice ∧
      ∀ x : Reg n, reflectionProgramMatrix gs *ᵥ Ket x =
        Ket (Function.update x (w 2) (x (w 2) ^^ f (x (w 0)) (x (w 1)))) := by
  let id₃ := Function.Embedding.refl (Reg 3)
  obtain ⟨gs,hl,hg,he⟩ := dense id₃ (by decide) (permMatrix_unitary (involutive f))
  have hid : pack id₃ = 1 := by ext i j; simp [pack,id₃,Matrix.one_apply]
  rw [hid,Matrix.mul_one,Matrix.one_mul] at he
  refine ⟨gs.map (route w),routed_legal _ hl,by simpa [cellPrice] using hg,?_⟩
  intro x
  let y := fun i => x (w i)
  let P := Proposal.insert w x
  have hp := Proposal.insert_place w x
  have hx : P y = x := Proposal.insert_same _ _ _ (fun _ => rfl)
  have hh := congrArg (fun M => M *ᵥ Ket y) (hp.program hl)
  have hv : reflectionProgramMatrix gs *ᵥ Ket y = Ket (cell f y) := by
    rw [he]
    exact applyGate_permMatrix_ket (involutive f) y
  change (_ * pack P) *ᵥ Ket y = (pack P * reflectionProgramMatrix gs) *ᵥ Ket y at hh
  rw [←Matrix.mulVec_mulVec,pack_ket,hx,←Matrix.mulVec_mulVec,hv,pack_ket,cell,
    hp.update,hx] at hh
  exact hh

/-- A fixed-cost cell applies at any three distinct physical wires. -/
theorem three (i j t : Fin n) (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (f : Bool → Bool → Bool) :
    ∃ gs : List (ReflectionGate n), reflectionLegal gs ∧ gs.length ≤ cellPrice ∧
      ∀ x : Reg n, reflectionProgramMatrix gs *ᵥ Ket x =
        Ket (Function.update x t (x t ^^ f (x i) (x j))) := by
  have hinj : Function.Injective ![i,j,t] := by
    intro a c
    fin_cases a <;> fin_cases c <;> simp [hij,hit,hjt,Ne.symm hij,Ne.symm hit,Ne.symm hjt]
  exact routed_cell ⟨_,hinj⟩ f

end Qatlib.Papers.LindbladSim16.MainResults.Wires
