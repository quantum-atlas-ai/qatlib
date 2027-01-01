/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotLogic.Access
public import Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation.Layout

@[expose] public section

/-!
# Exact logical action of the controlled signed swap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SlotLogic

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g k r s t : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)

variable {Q : Device Ω}
  {A B C : Signals (Ω × I)} {p q : Ω × I → Bool}
  {e f u : Ω → I ↪ Reg n}

open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic (Net source price)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
open scoped Classical

variable {D d m : ℕ} {v : Fin D ≃ Reg n} {U : Ω → Ports D} {P : Ω → Plane D}
  {x y : Ω × I → Fin D}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {d₀ : I ↪ Reg b} {ctrl : I → Bool}

/-- Conditional address permutation, with unchanged control data. -/
def move (ctrl : I → Bool) (U : Ω → Ports D) (v : Fin D ≃ Reg n) (c : Shade n)
    (ω : Ω) (z : I × Fin D) :=
  (z.1,if ctrl z.1 then exchange (U ω) v c z.2 else z.2)

/-- Row phase after the conditional address permutation. -/
def phase (ctrl : I → Bool) (U : Ω → Ports D) (P : Ω → Plane D) (v : Fin D ≃ Reg n)
    (c : Shade n) (b : Bool) (z : Ω × I × Fin D) :=
  ctrl z.2.1 && (P z.1).flag (U z.1) v c b z.2.2

theorem move_involutive (ctrl : I → Bool) (U : Ω → Ports D) (v : Fin D ≃ Reg n)
    (c : Shade n) (ω : Ω) : Function.Involutive (move ctrl U v c ω) := by
  rintro ⟨j,i⟩
  cases h : ctrl j <;> simp [move,h,involutive _ _ _ i]

private theorem criterion (u : Ports D) (v : Fin D ≃ Reg n) (c : Shade n) (i j : Fin D) :
    i = exchange u v c j ↔ permutation u v c i = j := by
  constructor
  · rintro rfl
    exact involutive _ _ _ _
  · rintro rfl
    exact (involutive _ _ _ _).symm

/-- The output-row phase and the canonical column action combine
to exactly the signed word in the sparse decomposition. -/
theorem selected [Fintype I] [DecidableEq I] (ctrl : I → Bool) (u : Ω → Ports D)
    (p : Ω → Plane D) (v : Fin D ≃ Reg n) (c : Shade n) (b : Bool) (ω : Ω) :
    Native.mark (fun x => phase ctrl u p v c b (ω,x)) * permMatrix (move ctrl u v c ω) =
      select (fun i => if ctrl i then (p ω).word (u ω) v c b else 1) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Native.mark,Matrix.diagonal_mul,permMatrix,Matrix.of_apply]
  by_cases he : i = j
  · subst j
    cases h : ctrl i
    · simp [move,phase,h,select,Native.sign,Matrix.one_apply]
    · simp [move,phase,h,select,Plane.word,SparseLists.matrix,criterion]
  · simp [move,he,select]

end Qatlib.Papers.LindbladSim16.MainResults.SlotLogic
