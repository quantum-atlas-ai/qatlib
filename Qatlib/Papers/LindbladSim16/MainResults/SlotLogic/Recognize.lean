/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotLogic.Access

@[expose] public section

/-!
# Circuit tests for address classes and reciprocal edges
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

theorem shade (hc : Constants A) (c : Shade n) {r s : Ω × I → Reg n}
    (hr : bits r ⊆ A) (hs : bits s ⊆ A) :
    Has A (fun z => decide (Matches c (r z) (s z))) (2*n+3) := by
  rcases c with _|⟨i,w⟩
  · exact ((Boolean.equal_bits hc r s hr hs).iff
      (fun _ => by rw [decide_eq_true_eq,decide_eq_true_eq]; rfl)).mono (by omega)
  · have h₁ := (available (p:=fun z => r z i) (hr ⟨i,rfl⟩)).binary
      (available (p:=fun z => s z i) (hs ⟨i,rfl⟩))
        (fun a b => decide (a = w ∧ b ≠ w))
    have h₂ := Boolean.every hc (fun z (j : Fin n) => decide (j < i → r z j = s z j))
      (fun j => (available (p:=fun z => r z j) (hr ⟨j,rfl⟩)).binary
        (available (p:=fun z => s z j) (hs ⟨j,rfl⟩))
        (fun a b => decide (j < i → a = b)))
    rw [Fintype.card_fin] at h₂
    exact ((h₁.binary h₂ Bool.and).iff (fun _ => by
      simp only [Bool.and_eq_true,decide_eq_true_eq]; simp only [Matches,and_assoc])).mono (by omega)

private theorem hit (v : Fin D ≃ Reg n) (u : Fin D → Option (Fin D)) (i j : Fin D) :
    (u i).isSome = true ∧ v (atLine u i) = v j ↔ u i = some j := by
  cases h : u i <;> simp [atLine,h]

theorem pointer (hc : Constants A) {u : Ω → Fin D → Option (Fin D)}
    (hv : positions v u x ⊆ A) (hy : bits (fun z => v (y z)) ⊆ A) :
    Has A (fun z => decide (u z.1 (x z) = some (y z))) (2*n+1) := by
  have he := Boolean.equal_bits hc (fun z => v (atLine (u z.1) (x z))) _
    (fun _ ht => hv (.inl ht)) hy
  have hu := available (p:=fun z : Ω × I => (u z.1 (x z)).isSome) (hv (.inr rfl))
  exact ((hu.binary he Bool.and).iff (fun z => by
    simp only [Bool.and_eq_true,decide_eq_true_eq,hit])).mono (by omega)

/-- Testing both directions is essential for arbitrary, independently
ordered row and column slots. -/
theorem edge (hc : Constants A) (c : Shade n)
    (hx : bits (fun z => v (x z)) ⊆ A) (hy : bits (fun z => v (y z)) ⊆ A)
    (hr : positions v (fun ω => (U ω).row) x ⊆ A)
    (hs : positions v (fun ω => (U ω).col) y ⊆ A) :
    Has A (fun z => decide (Edge (U z.1) v c (x z) (y z))) (6*n+7) := by
  have ht := (pointer hc hr hy).and_iff ((pointer hc hs hx).and_iff (shade hc c hx hy))
  exact (ht.iff (fun _ => by rw [decide_eq_true_eq,decide_eq_true_eq]; rfl)).mono (by omega)

end Qatlib.Papers.LindbladSim16.MainResults.SlotLogic
