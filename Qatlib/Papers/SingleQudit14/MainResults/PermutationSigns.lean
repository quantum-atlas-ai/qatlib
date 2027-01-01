/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SingleQudit14.MainResults.ClassicalOrientation
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

/-!
# Ordinary parity and cyclic orientation

The six permutations in Equations (1) and (2) of arXiv:1403.5861v3 exhaust
the qutrit permutation group. Their ordinary signs agree with the directions
of the measured pointers. In the ququart example the same terminology can
be misleading. The positive translation in `U₂` is odd, whereas the negative
reflection in `U₅` is even.
-/

set_option autoImplicit false

namespace Qatlib.Papers.SingleQudit14.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Equiv.Perm

/-- A shift together with one direction bit specifies a promised permutation. -/
def cyclicInput {d : ℕ} (a : Bool × ZMod d) : Equiv.Perm (ZMod d) :=
  if a.1 then rotPerm a.2 else reflPerm a.2

/-- For every dimension at least three the promise has exactly `2d` distinct
inputs. The proof uses disjointness of the two families. -/
theorem cyclic_inputs_distinct {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    Function.Injective (cyclicInput (d := d)) := by
  rintro ⟨b,s⟩ ⟨c,t⟩ h
  cases b <;> cases c
  · exact Prod.ext rfl (reflPerm_injective h)
  · exact (rotPerm_ne_reflPerm hd t s h.symm).elim
  · exact (rotPerm_ne_reflPerm hd s t h).elim
  · exact Prod.ext rfl (rotPerm_injective h)

/-- Every qutrit permutation is either a rotation or a reflection. -/
theorem qutrit_all_inputs (f : Equiv.Perm (ZMod 3)) :
    IsPositiveCyclic f ∨ IsNegativeCyclic f := by
  have hb : Function.Bijective (cyclicInput (d := 3)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨cyclic_inputs_distinct (by decide), ?_⟩
    rw [Fintype.card_prod, Fintype.card_bool, ZMod.card, Fintype.card_perm, ZMod.card]
    decide
  obtain ⟨⟨b, a⟩, rfl⟩ := hb.2 f
  cases b
  · exact Or.inr ⟨a, rfl⟩
  · exact Or.inl ⟨a, rfl⟩

/-- Each of the three qutrit reflections is a single transposition. -/
theorem qutrit_reflection_sign (a : ZMod 3) : sign (reflPerm a) = -1 := by
  have h₀ : reflPerm (0 : ZMod 3) = Equiv.swap 1 (-1) := by
    apply Equiv.ext
    decide
  have h₁ : reflPerm (1 : ZMod 3) = Equiv.swap 0 1 := by
    apply Equiv.ext
    decide
  have h₂ : reflPerm (-1 : ZMod 3) = Equiv.swap 0 (-1) := by
    apply Equiv.ext
    decide
  rcases (show ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 by decide) a with h | h | h
  · rw [h, h₀, sign_swap (by decide)]
  · rw [h, h₁, sign_swap (by decide)]
  · rw [h, h₂, sign_swap (by decide)]

/-- Each qutrit rotation is even, including the zero shift. -/
theorem qutrit_rotation_sign (a : ZMod 3) : sign (rotPerm a) = 1 := by
  have he : rotPerm a = reflPerm a * reflPerm 0 := by
    ext i
    simp [sub_eq_add_neg, add_comm]
  rw [he, Equiv.Perm.sign_mul, qutrit_reflection_sign, qutrit_reflection_sign, neg_mul_neg, one_mul]

/-- On the entire qutrit permutation group, the probabilities at `+1` and `-1`
give the ordinary even and odd verdicts respectively. The middle outcome never
occurs. There is no promise hypothesis. -/
theorem qutrit_parity_readout (f : Equiv.Perm (ZMod 3)) :
    let ψ := Run (permMatrix f) (orientationCircuit 3) (Ket 1)
    QueryCount (orientationCircuit 3) = 1 ∧ Normalized ψ ∧
    BornProb ψ 0 = 0 ∧ BornProb ψ 1 = (if sign f = 1 then 1 else 0) ∧
      BornProb ψ (-1) = (if sign f = -1 then 1 else 0) := by
  intro ψ
  refine ⟨rfl, (orientation_normalized f 1).2, ?_⟩
  rcases qutrit_all_inputs f with hp | hn
  · have h (i : ZMod 3) := (orientation_readout f 1 i).1 hp
    obtain ⟨a, rfl⟩ := hp
    dsimp only [ψ]
    rw [h, h, h, qutrit_rotation_sign]
    simp [show (-1 : ZMod 3) ≠ 1 by decide, show (1 : ℤˣ) ≠ -1 by decide]
  · have h (i : ZMod 3) := (orientation_readout f 1 i).2 hn
    obtain ⟨a, rfl⟩ := hn
    dsimp only [ψ]
    rw [h, h, h, qutrit_reflection_sign]
    simp [show (1 : ZMod 3) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide]

/-- Equations (5) and (6) give a four-cycle and a reversal. With zero-based
labels the former returns one and the latter returns three, in conflict with
interpreting positive as even and negative as odd. -/
theorem ququart_sign_witness :
    let u₂ := rotPerm (1 : ZMod 4)
    let u₅ := reflPerm (3 : ZMod 4)
    IsPositiveCyclic u₂ ∧ sign u₂ = -1 ∧
    BornProb (Run (permMatrix u₂) (orientationCircuit 4) (Ket 1)) 1 = 1 ∧
    IsNegativeCyclic u₅ ∧ sign u₅ = 1 ∧
    BornProb (Run (permMatrix u₅) (orientationCircuit 4) (Ket 1)) (-1) = 1 := by
  have h₂ : rotPerm (1 : ZMod 4) =
      Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1 := by
    apply Equiv.ext
    decide
  have h₅ : reflPerm (3 : ZMod 4) = Equiv.swap 0 3 * Equiv.swap 1 2 := by
    apply Equiv.ext
    decide
  dsimp only
  refine ⟨⟨1, rfl⟩, ?_, ?_, ⟨3, rfl⟩, ?_, ?_⟩
  · rw [h₂, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, sign_swap (by decide), sign_swap (by decide),
      sign_swap (by decide)]
    simp
  · simpa using (orientation_readout (rotPerm (1 : ZMod 4)) 1 1).1 ⟨1, rfl⟩
  · rw [h₅, Equiv.Perm.sign_mul, sign_swap (by decide), sign_swap (by decide)]
    simp
  · simpa using (orientation_readout (reflPerm (3 : ZMod 4)) 1 (-1)).2 ⟨3, rfl⟩

/-- At two levels the translations and reflections coincide, and one classical
value determines the ordinary permutation sign. -/
theorem qubit_single_value (f : Equiv.Perm (ZMod 2)) :
    (∀ a : ZMod 2, rotPerm a = reflPerm a) ∧
    sign f = (if f 0 = 0 then 1 else -1) := by
  constructor
  · intro a
    apply Equiv.ext
    exact (show ∀ b x : ZMod 2, rotPerm b x = reflPerm b x by decide) a
  · have cases₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hne := f.injective.ne (by decide : (0 : ZMod 2) ≠ 1)
    rcases cases₂ (f 0) with h | h
    · have h1 := (cases₂ (f 1)).resolve_left (fun he => hne (h.trans he.symm))
      have he : f = 1 := by
        ext x
        rcases cases₂ x with rfl | rfl
        · exact h
        · exact h1
      rw [ite_eq_left h, he, Equiv.Perm.sign_one]
    · have h1 := (cases₂ (f 1)).resolve_right (fun he => hne (h.trans he.symm))
      have he : f = Equiv.swap 0 1 := by
        ext x
        rcases cases₂ x with rfl | rfl
        · rw [Equiv.swap_apply_left, h]
        · rw [Equiv.swap_apply_right, h1]
      rw [h, he, sign_swap (by decide), ite_eq_right (by decide)]

end Qatlib.Papers.SingleQudit14.MainResults
