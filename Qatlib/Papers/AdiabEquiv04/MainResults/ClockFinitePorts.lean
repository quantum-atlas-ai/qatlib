/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.FinCases
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockTapeEmbedding

@[expose] public section

/-!
# Place a three-tape subprogram in a larger clock compiler

The three physical tapes have distinct addresses. The complement
retains its tape contents throughout the subprogram.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.ClockTape

/-- Number a selected triple of distinct tape addresses. -/
def slot {K : Type} [DecidableEq K] (p : Fin 3 → K) (k : K) : Option (Fin 3) :=
  if k = p 0 then some 0 else if k = p 1 then some 1 else if k = p 2 then some 2 else none

/-- Reading a selected address recovers its own slot. -/
theorem slot_at {K : Type} [DecidableEq K] (p : Fin 3 → K) (hp : Function.Injective p)
    (i : Fin 3) : slot p (p i) = some i := by
  have h10 : p 1 ≠ p 0 := fun h => (by decide : (1 : Fin 3) ≠ 0) (hp h)
  have h20 : p 2 ≠ p 0 := fun h => (by decide : (2 : Fin 3) ≠ 0) (hp h)
  have h21 : p 2 ≠ p 1 := fun h => (by decide : (2 : Fin 3) ≠ 1) (hp h)
  fin_cases i
  · simp [slot]
  · change slot p (p 1) = some 1
    simp [slot, h10]
  · change slot p (p 2) = some 2
    simp [slot, h20, h21]

/-- Addresses outside the three selected tapes. -/
abbrev Unused {K : Type} [DecidableEq K] (p : Fin 3 → K) := {k // slot p k = none}

/-- Classify a tape by its selected port or its membership in the complement. -/
def classify {K : Type} [DecidableEq K] (p : Fin 3 → K) (k : K) : Fin 3 ⊕ Unused p :=
  if h₀ : k = p 0 then .inl 0 else if h₁ : k = p 1 then .inl 1 else if h₂ : k = p 2 then .inl 2
    else .inr ⟨k, by simp [slot, h₀, h₁, h₂]⟩

/-- Split the tape addresses into the selected triple and its complement. -/
def threeOrder {K : Type} [DecidableEq K] (p : Fin 3 → K) (hp : Function.Injective p) :
    K ≃ Fin 3 ⊕ Unused p where
  toFun := classify p
  invFun := Sum.elim p Subtype.val
  left_inv k := by
    unfold classify
    split
    · exact (by assumption : k = p 0).symm
    · split
      · exact (by assumption : k = p 1).symm
      · split
        · exact (by assumption : k = p 2).symm
        · rfl
  right_inv x := by
    cases x with
    | inl i =>
      change classify p (p i) = .inl i
      have h10 : p 1 ≠ p 0 := fun h => (by decide : (1 : Fin 3) ≠ 0) (hp h)
      have h20 : p 2 ≠ p 0 := fun h => (by decide : (2 : Fin 3) ≠ 0) (hp h)
      have h21 : p 2 ≠ p 1 := fun h => (by decide : (2 : Fin 3) ≠ 1) (hp h)
      fin_cases i
      · simp [classify]
      · change classify p (p 1) = .inl 1
        simp [classify, h10]
      · change classify p (p 2) = .inl 2
        simp [classify, h20, h21]
    | inr k =>
      change classify p k.val = .inr k
      have hn (i : Fin 3) : k.val ≠ p i := by
        intro h
        have hs := k.property
        rw [h, slot_at p hp i] at hs
        contradiction
      simp [classify, hn]
/-- The larger tape address of each selected native port. -/
theorem three_order_symm {K : Type} [DecidableEq K] (p : Fin 3 → K) (hp : Function.Injective p)
    (i : Fin 3) : (threeOrder p hp).symm (.inl i) = p i := rfl

/-- Overwrite the selected triple, leaving every other address intact. -/
def overlay {K A : Type} [DecidableEq K] (p : Fin 3 → K) (localTapes : Fin 3 → List A)
    (extra : K → List A) (k : K) : List A :=
  if k = p 0 then localTapes 0 else if k = p 1 then localTapes 1
    else if k = p 2 then localTapes 2 else extra k

/-- The concrete three-address overlay agrees with the ordinary tape embedding. -/
theorem tapes_three {K A : Type} [DecidableEq K] (p : Fin 3 → K) (hp : Function.Injective p)
    (localTapes : Fin 3 → List A) (extra : K → List A) :
    tapes id (threeOrder p hp) localTapes (fun k => extra k.val) =
      overlay p localTapes extra := by
  funext k
  change (classify p k).elim (fun i => (localTapes i).map id) (fun j => extra j.val) =
    overlay p localTapes extra k
  by_cases h₀ : k = p 0
  · simp [classify, overlay, h₀]
  by_cases h₁ : k = p 1
  · have h10 : p 1 ≠ p 0 := fun h => (by decide : (1 : Fin 3) ≠ 0) (hp h)
    simp [classify, overlay, h₁, h10]
  by_cases h₂ : k = p 2
  · have h20 : p 2 ≠ p 0 := fun h => (by decide : (2 : Fin 3) ≠ 0) (hp h)
    have h21 : p 2 ≠ p 1 := fun h => (by decide : (2 : Fin 3) ≠ 1) (hp h)
    simp [classify, overlay, h₂, h20, h21]
  · simp [classify, overlay, h₀, h₁, h₂]

end Qatlib.Papers.AdiabEquiv04.MainResults.ClockTape
