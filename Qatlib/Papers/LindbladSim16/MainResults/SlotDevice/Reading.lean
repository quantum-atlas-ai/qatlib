/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotDevice.Oracle

@[expose] public section

/-!
# Reading positions, padding and signed digits directly from full responses
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SlotDevice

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

variable {D d m l : ℕ} {v : Fin D ≃ Reg n} {U : Ω → Ports D} {P : Ω → Plane D}
  {x y : Ω × I → Fin D}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {d₀ : I ↪ Reg b} {ctrl : I → Bool}

open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots)
open Qatlib.Papers.LindbladSim16.MainResults.SlotLogic (Access)

variable (v : Fin D ≃ Reg n) (F : Format J l) (T : Ω → J → Input D d) (j : J)

/-- One labeled bit of the reply, physically at the same index
for every address and every unknown input. -/
def answers (col : Bool) (k : Fin d) (x : Ω × I → Fin D) :=
  QueryLogic.reply (device v F T) (j,col,k) (fun z => v (x z))

theorem read (col : Bool) (k : Fin d) (x : Ω × I → Fin D) (w : Field n l)
    (z : Ω × I) :
    answers v F T j col k x z (index n l w) =
      field v F j (x z) (LocalSlots.replies (T z.1 j).slots col (x z) k) w := by
  simp [answers,QueryLogic.reply,device]

theorem positions {u : Ω → Fin D → Option (Fin D)} (col : Bool) (k : Fin d)
    (x : Ω × I → Fin D)
    (h : ∀ ω i, (LocalSlots.replies (T ω j).slots col i k).map Prod.fst = u ω i) :
    SlotLogic.positions v u x ⊆ bits (answers v F T j col k x) := by
  rintro _ (⟨i,rfl⟩|rfl)
  · refine ⟨index n l (.inr (.inl i)),funext fun z => ?_⟩
    refine (read v F T j col k x (.inr (.inl i)) z).trans ?_
    rw [field,h]
    rfl
  · refine ⟨index n l (.inl ()),funext fun z => ?_⟩
    refine (read v F T j col k x (.inl ()) z).trans ?_
    rw [field,←h]
    cases LocalSlots.replies (T z.1 j).slots col (x z) k <;> rfl

/-- A signed digit is a bit of the reported row value. In particular
an absent row candidate cannot leak any other matrix entry. -/
theorem value (k : Fin d × Fin d) (x : Ω × I → Fin D) (s : Bool) (w : Option (Fin (l+1))) :
    SlotLogic.value (fun ω => ports (T ω j).slots k) x
      (fun ω r c => F j ((T ω j).matrix r c) s w) ∈ bits (answers v F T j false k.1 x) := by
  refine ⟨index n l (.inr (.inr (s,w))),funext fun z => ?_⟩
  refine (read v F T j false k.1 x (.inr (.inr (s,w))) z).trans ?_
  rw [field]
  simp only [LocalSlots.replies,Bool.false_eq_true,ite_false,SlotLogic.value,ports]
  cases LocalSlots.lookup ((T z.1 j).slots.row (x z)) k.1 <;> rfl

/-- One common digit plane of the unknown matrix. -/
def plane (s : Bool) (w : Fin (l+1)) (ω : Ω) : Plane D where
  enabled i a := F j ((T ω j).matrix i a) s (some w)
  minus i a := F j ((T ω j).matrix i a) s none

end Qatlib.Papers.LindbladSim16.MainResults.SlotDevice
