/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotLogic.Recognize

@[expose] public section

/-!
# Testing both directions of a sparse matching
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

variable {c : Shade n}

/-- The common readout of the primary and reciprocal queries. -/
structure Ready (A : Signals (Ω × I)) (v : Fin D ≃ Reg n) (U : Ω → Ports D)
    (P : Ω → Plane D) (x : Ω × I → Fin D) : Prop where
  /-- Both fixed header bits. -/
  constants : Constants A
  /-- The original address. -/
  input : bits (fun z => v (x z)) ⊆ A
  /-- All four required answers. -/
  answers : replies v U P x ⊆ A

namespace Ready

variable (h : Ready A v U P x)
include h

theorem row_bits : bits (fun z => v (forward U x z)) ⊆ A :=
  fun _ ht => h.answers (.inl (.inl (.inl (.inl ht))))

theorem col_bits : bits (fun z => v (backward U x z)) ⊆ A :=
  fun _ ht => h.answers (.inr (.inl (.inl ht)))

theorem front (c : Shade n) :
    Has A (fun z => decide (Front (U z.1) v c (x z))) (6*n+7) := by
  have ht := edge (U:=U) h.constants c h.input h.row_bits
    (fun _ ht => h.answers (.inl (.inl (.inl ht))))
    (fun _ ht => h.answers (.inl (.inr ht)))
  exact ht.iff (fun _ => by rw [decide_eq_true_eq,decide_eq_true_eq]; rfl)

theorem back (c : Shade n) :
    Has A (fun z => decide (Back (U z.1) v c (x z))) (6*n+7) := by
  have ht := edge (U:=U) h.constants c h.col_bits h.input
    (fun _ ht => h.answers (.inr (.inr (.inl ht))))
    (fun _ ht => h.answers (.inr (.inl ht)))
  exact ht.iff (fun _ => by rw [decide_eq_true_eq,decide_eq_true_eq]; rfl)

theorem enabled : value U x (fun ω => (P ω).enabled) ∈ A :=
  h.answers (.inl (.inl (.inr (.inl rfl))))

theorem minus : value U x (fun ω => (P ω).minus) ∈ A :=
  h.answers (.inl (.inl (.inr (.inr rfl))))

end Ready

end Qatlib.Papers.LindbladSim16.MainResults.SlotLogic
