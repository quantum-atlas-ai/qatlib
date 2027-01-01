/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotLogic.Program

@[expose] public section

/-!
# Primitives for selected positions of a chronological record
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

theorem Test.fixed (Ω : Type) (d₀ : I ↪ Reg b) (v : Fin D ≃ Reg n) (bit : Bool) :
    Test Ω d₀ v (fun _ => bit) 0 :=
  Wires.Net.subset (Set.singleton_subset_iff.mpr (.inr ⟨bit,rfl⟩))

theorem Test.equals [DecidableEq J] {f : J ↪ Reg k} {j : I → J}
    (Ω : Type) (v : Fin D ≃ Reg n) (hr : Proposal.Reads d₀ f j) (z : J) :
    Test Ω d₀ v (fun i => decide (j i = z)) (k*2) := by
  let A := source Ω (pair d₀ v.toEmbedding)
  have hc : Constants A := fun b => .inr ⟨b,rfl⟩
  have hd : bits (fun u : Ω × I × Fin D => d₀ u.2.1) ⊆ A :=
    Boolean.first_bits (e:=d₀) (f:=v.toEmbedding) (x:=Prod.snd) Set.subset_union_left
  exact Boolean.equals hc (Boolean.read hd hr) z

theorem Test.increase (ht : Test Ω d₀ v ctrl k) (ha : k ≤ a) :
    Test Ω d₀ v ctrl a :=
  Wires.Net.increase ht ha

end Qatlib.Papers.LindbladSim16.MainResults.SlotLogic
