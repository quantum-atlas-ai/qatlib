/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The last two modes of the ordered spectral list

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℝ}
variable {x y u v z : V → ℝ} {E F G a b c d t s : ℝ}


/-- The indexing equivalence used by the matrix spectral theorem. -/
def ordering (V : Type) [Fintype V] : Fin (Fintype.card V) ≃ V :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

/-- The smallest level is last in the nonincreasing list. -/
def bottomIndex (V : Type) [Fintype V] [Nonempty V] : V :=
  ordering V ⟨Fintype.card V-1,by have := Fintype.card_pos (α := V); omega⟩

/-- Penultimate position with multiplicity, extended by the sole entry in dimension one. -/
def nextIndex (V : Type) [Fintype V] [Nonempty V] : V :=
  ordering V ⟨Fintype.card V-2,by have := Fintype.card_pos (α := V); omega⟩

variable [Nonempty V]

/-- Physical ground energy. -/
def low (h : H.IsHermitian) := h.eigenvalues (bottomIndex V)

/-- First excited energy, counting multiplicity. -/
def second (h : H.IsHermitian) := h.eigenvalues (nextIndex V)

/-- The chosen ground-state vector has real entries. -/
def ground (h : H.IsHermitian) := mode h (bottomIndex V)

/-- All levels dominate the last. -/
theorem low_le (h : H.IsHermitian) (i : V) : low h ≤ h.eigenvalues i := by
  apply h.eigenvalues₀_antitone
  change (ordering V).symm i ≤ (ordering V).symm (bottomIndex V)
  rw [bottomIndex,Equiv.symm_apply_apply]
  change ((ordering V).symm i).val ≤ Fintype.card V-1
  omega

/-- All levels except the last dominate the penultimate one. -/
theorem second_le (h : H.IsHermitian) (i : V) (hi : i ≠ bottomIndex V) :
    second h ≤ h.eigenvalues i := by
  apply h.eigenvalues₀_antitone
  change (ordering V).symm i ≤ (ordering V).symm (nextIndex V)
  have hn : (ordering V).symm i ≠ (ordering V).symm (bottomIndex V) :=
    (ordering V).symm.injective.ne hi
  rw [bottomIndex,Equiv.symm_apply_apply] at hn
  rw [nextIndex,Equiv.symm_apply_apply]
  have hn' := mt Fin.ext hn
  change ((ordering V).symm i).val ≠ Fintype.card V-1 at hn'
  change ((ordering V).symm i).val ≤ Fintype.card V-2
  omega

/-- The two distinguished positions are distinct in dimension at least two. -/
theorem next_ne_bottom (V : Type) [Fintype V] [Nontrivial V] :
    nextIndex V ≠ bottomIndex V := by
  have hv : 1 < Fintype.card V := Fintype.one_lt_card
  intro he
  have h := (ordering V).injective he
  have := congrArg Fin.val h
  dsimp at this
  omega

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
