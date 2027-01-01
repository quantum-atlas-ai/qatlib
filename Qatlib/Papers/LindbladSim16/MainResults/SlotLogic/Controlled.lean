/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotLogic.Route

@[expose] public section

/-!
# Controlling a local signed swap without controlled oracle access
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

/-- The control bit conditions only the classical destination and
phase. All four calls use the ordinary, unconditional XOR interface. -/
theorem controlled_destination (h : Ready A v U P x) (c : Shade n) (hp : p ∈ A) :
    Wires.Net A (bits (fun z => v (if p z then exchange (U z.1) v c (x z) else x z)))
      (21*n+14) := by
  let f := fun z => exchange (U z.1) v c (x z)
  let C := A ∪ bits (fun z => v (f z))
  have hu := Boolean.mux (A:=C) (p:=p) (e:=v) (x:=f) (y:=x) (.inl hp)
    Set.subset_union_right (h.input.trans Set.subset_union_left)
  exact ((h.destination c).chain hu).increase (by omega)

theorem controlled_sign (h : Ready A v U P x) (c : Shade n) (b : Bool) (hp : p ∈ A) :
    Has A (fun z => p z && (P z.1).flag (U z.1) v c b (x z)) (6*n+12) :=
  ((available hp).binary (h.sign c b) Bool.and).mono (by omega)

/-- A conservative cell count common to the address and phase
networks, including full-width calls. -/
def budget (Q : Device Ω) (n a : ℕ) := a+4*price Q+(21*n+14)


theorem before (h : Access Q v U P) (hx : bits (fun z => v (x z)) ⊆ A)
    (hp : Wires.Net A {p} a) :
    Net Q A ((A ∪ {p}) ∪ replies v U P x) (a+4*price Q) := by
  have hu := (h.four x).left (hx.trans (Set.subset_union_left (t:={p})))
  exact (Net.known Q hp).keep.trans hu.keep

theorem ready (hc : Constants A) (hx : bits (fun z => v (x z)) ⊆ A) :
    Ready ((A ∪ {p}) ∪ replies v U P x) v U P x :=
  ⟨hc.mono (fun _ ht => .inl (.inl ht)),fun _ ht => .inl (.inl (hx ht)),
    Set.subset_union_right⟩

namespace Access

variable (h : Access Q v U P) (hc : Constants A) (hx : bits (fun z => v (x z)) ⊆ A)
  (hp : Wires.Net A {p} a)
include h hc hx hp

theorem route (c : Shade n) :
    Net Q A (bits (fun z => v (if p z then exchange (U z.1) v c (x z) else x z)))
      (budget Q n a) := by
  have hs := ready (U:=U) (P:=P) (p:=p) hc hx
  exact (before h hx hp).trans (Net.known Q (controlled_destination hs c (.inl (.inr rfl))))

theorem phase (c : Shade n) (b : Bool) :
    Net Q A {fun z => p z && (P z.1).flag (U z.1) v c b (x z)} (budget Q n a) := by
  have hs := ready (U:=U) (P:=P) (p:=p) hc hx
  have ht := controlled_sign (p:=p) hs c b (.inl (.inr rfl))
  exact ((before h hx hp).trans (Net.known Q ht)).mono (by unfold budget; omega)

end Access

end Qatlib.Papers.LindbladSim16.MainResults.SlotLogic
