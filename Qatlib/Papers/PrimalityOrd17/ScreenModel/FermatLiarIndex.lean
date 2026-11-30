/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

@[expose] public section

/-!
# A subgroup bound for Fermat liars

The argument after Theorem 3 of [DonisVelaGarciaEscartin2017] uses the kernel of
the power map on the units of the residue ring. A Fermat witness makes
the kernel proper. Its index is then at least two, giving at least half
of the unit residues as witnesses. The bound concerns uniform sampling
from units and assumes an existing witness.

[Fixed preprint](https://arxiv.org/abs/1711.02616v1)
-/

set_option autoImplicit false

namespace Qatlib.Papers.PrimalityOrd17.ScreenModel

/-- The units that pass the Fermat congruence form the power-map kernel. -/
def fermatLiars (n : ℕ) : Subgroup (ZMod n)ˣ :=
  (powMonoidHom (n - 1)).ker

/-- Membership in the liar subgroup is exactly the Fermat congruence on units. -/
theorem mem_fermat_liars_iff {n : ℕ} (a : (ZMod n)ˣ) :
    a ∈ fermatLiars n ↔ a ^ (n - 1) = 1 := Iff.rfl

/-- If a unit fails the congruence, at most half of the unit residues pass it. -/
theorem twice_liars_le_units {n : ℕ}
    (h : ∃ a : (ZMod n)ˣ, a ^ (n - 1) ≠ 1) :
    2 * Nat.card (fermatLiars n) ≤ Nat.card (ZMod n)ˣ := by
  obtain ⟨a, ha⟩ := h
  have hproper : fermatLiars n ≠ ⊤ := by
    intro he
    exact ha ((mem_fermat_liars_iff a).1 (by rw [he]; exact Subgroup.mem_top a))
  have hi : 2 ≤ (fermatLiars n).index := (fermatLiars n).one_lt_index_of_ne_top hproper
  rw [← (fermatLiars n).index_mul_card]
  exact Nat.mul_le_mul_right _ hi

/-- At least half of the unit residues are witnesses whenever one is. -/
theorem units_le_twice_witnesses {n : ℕ} [NeZero n]
    (h : ∃ a : (ZMod n)ˣ, a ^ (n - 1) ≠ 1) :
    Nat.card (ZMod n)ˣ ≤ 2 * Nat.card {a : (ZMod n)ˣ // a ^ (n - 1) ≠ 1} := by
  classical
  let p : (ZMod n)ˣ → Prop := fun a => a ^ (n - 1) = 1
  have hp : Nat.card (fermatLiars n) = Fintype.card {a // p a} := by
    calc
      _ = Nat.card {a // p a} := rfl
      _ = _ := Nat.card_eq_fintype_card
  have ht := twice_liars_le_units h
  rw [hp, Nat.card_eq_fintype_card] at ht
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl p]
  omega

end Qatlib.Papers.PrimalityOrd17.ScreenModel
