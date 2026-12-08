/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# Logical labels and shared input-pair ancillas

[PudenzLidar2013], §V.E, counts weak-classifier descriptors by an ordered pair
of distinct inputs, a distinguished output and a binary truth table. The product
ancilla depends only on the unordered input pair, so both orderings can use one
logical register. These are logical counts before any embedding of interactions.
-/

@[expose] public section

namespace Qatlib.Papers.AdiabLearn11.TrainingEncode

/-- A labelled two-input classifier as counted in Eq. (77). -/
abbrev ClassifierLabel (n m : ℕ) :=
  ↥((Finset.univ : Finset (Fin n)).offDiag) × Fin m × (Bool × Bool → Bool)

/-- Counting descriptors retains truth-equivalent functions carrying different labels. -/
theorem classifier_label_card (n m : ℕ) :
    Fintype.card (ClassifierLabel n m) = 16 * n * (n - 1) * m := by
  simp only [ClassifierLabel, Fintype.card_prod, Fintype.card_coe, Finset.offDiag_card,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  rw [← Nat.mul_sub_one]
  ring

/-- Product ancillas of a full dictionary are indexed by two-element input subsets. -/
abbrev PairAncilla (n : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard 2)

/-- The shared ancilla for a descriptor uses the two inputs as an unordered pair. -/
def pairAncillaOfLabel {n m : ℕ} (d : ClassifierLabel n m) : PairAncilla n := by
  obtain ⟨⟨⟨i, j⟩, h⟩, _⟩ := d
  have hij : i ≠ j := (Finset.mem_offDiag.mp h).2.2
  exact ⟨{i,j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hij]⟩⟩

/-- The shared register stores the intended product on the two labelled inputs. -/
theorem pair_ancilla_product {n m : ℕ} (d : ClassifierLabel n m) (x : Fin n → Bool) :
    (∀ k ∈ (pairAncillaOfLabel d).val, x k = true) ↔
      x d.1.val.1 = true ∧ x d.1.val.2 = true := by
  rcases d with ⟨⟨⟨i,j⟩, h⟩, rest⟩
  simp [pairAncillaOfLabel]

/-- The full logical register has n inputs, m outputs and one ancilla per unordered pair. -/
theorem shared_register_card (n m : ℕ) :
    Fintype.card (Fin n ⊕ Fin m ⊕ PairAncilla n) = n + m + n.choose 2 := by
  simp [PairAncilla, add_assoc]

/-- Sharing one product bit per pair meets the source testing-register bound. -/
theorem shared_register_card_le (n m : ℕ) :
    Fintype.card (Fin n ⊕ Fin m ⊕ PairAncilla n) ≤ n + m + n ^ 2 := by
  rw [shared_register_card]
  exact Nat.add_le_add_left (Nat.choose_le_pow n 2) _

/-- An exhaustive suite of q single-input tests covers at most q Boolean inputs;
surjectivity therefore forces at least 2^n tests on n unconstrained bits. -/
theorem exhaustive_test_count_le {n q : ℕ} (suite : Fin q → Fin n → Bool)
    (h : Function.Surjective suite) : 2 ^ n ≤ q := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_surjective suite h

end Qatlib.Papers.AdiabLearn11.TrainingEncode
