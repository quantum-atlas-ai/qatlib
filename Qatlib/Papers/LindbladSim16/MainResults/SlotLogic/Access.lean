/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryLogic.Execute
public import Qatlib.Papers.LindbladSim16.MainResults.LocalSlots.Plane
public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.Route
public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.Read

@[expose] public section

/-!
# Information required from two fixed sparse slots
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

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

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

/-- A pointer is available along with the bit distinguishing it
from padding. A padded pointer denotes the input line. -/
def positions (v : Fin D ≃ Reg n) (a : Ω → Fin D → Option (Fin D)) (x : Ω × I → Fin D) :=
  bits (fun z => v (atLine (a z.1) (x z))) ∪
    ({fun z => (a z.1 (x z)).isSome} : Signals (Ω × I))

/-- A sign or digit of the row's returned value. Padding is encoded
by zero regardless of the diagonal entry. -/
def value (U : Ω → Ports D) (x : Ω × I → Fin D) (p : Ω → Fin D → Fin D → Bool)
    (z : Ω × I) : Bool :=
  (((U z.1).row (x z)).map (p z.1 (x z))).getD false

def row (v : Fin D ≃ Reg n) (U : Ω → Ports D) (P : Ω → Plane D) (x : Ω × I → Fin D) :=
  positions v (fun ω => (U ω).row) x ∪
    ({value U x (fun ω => (P ω).enabled),value U x (fun ω => (P ω).minus)} :
      Signals (Ω × I))

def col (v : Fin D ≃ Reg n) (U : Ω → Ports D) (x : Ω × I → Fin D) :=
  positions v (fun ω => (U ω).col) x

/-- Each half is charged the width of a complete query including
all address, reply and scratch bits, even when only one bit plane
of a row value is used. -/
structure Access (Q : Device Ω) (v : Fin D ≃ Reg n) (U : Ω → Ports D) (P : Ω → Plane D) :
    Prop where
  /-- The fixed row slot, addressed by a visible logical line. -/
  rows : ∀ {J : Type} (x : Ω × J → Fin D),
    Net Q (bits (fun z => v (x z))) (row v U P x) (price Q)
  /-- The fixed column slot, addressed by a visible logical line. -/
  cols : ∀ {J : Type} (x : Ω × J → Fin D),
    Net Q (bits (fun z => v (x z))) (col v U x) (price Q)

/-- The addresses of the two reciprocal queries. -/
def forward (U : Ω → Ports D) (x : Ω × I → Fin D) (z : Ω × I) :=
  atLine (U z.1).row (x z)

def backward (U : Ω → Ports D) (x : Ω × I → Fin D) (z : Ω × I) :=
  atLine (U z.1).col (x z)

def replies (v : Fin D ≃ Reg n) (U : Ω → Ports D) (P : Ω → Plane D) (x : Ω × I → Fin D) :=
  (row v U P x ∪ col v U (forward U x)) ∪
    (col v U x ∪ row v U P (backward U x))

/-- Two primary lookups and two reciprocal lookups suffice, with
no scan of unrelated rows, columns or slots. -/
theorem Access.four (h : Access Q v U P) (x : Ω × I → Fin D) :
    Net Q (bits (fun z => v (x z))) (replies v U P x) (4 * price Q) := by
  have hr := (h.rows x).trans ((h.cols (forward U x)).left
    (C:=row v U P x) (fun _ ht => .inl (.inl ht))).keep
  have hc := (h.cols x).trans ((h.rows (backward U x)).left
    (C:=col v U x) (fun _ ht => .inl ht)).keep
  exact (hr.both hc).mono (by omega)

end Qatlib.Papers.LindbladSim16.MainResults.SlotLogic
