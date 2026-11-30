/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform finite products and fixed-size leaf lists

The number of size-`r` subsets of a size-`B` universe that contain a fixed
entry is `choose (B - 1) (r - 1)`. Dividing by `choose B r` yields `r / B`.
For an independent product of leaf lists, one multiplies these fractions.
The single-entry exchange characterization describes a neighboring pair.
-/

@[expose] public section

namespace Qatlib.Concepts.JoinWalk.LeafSampling

open scoped BigOperators

/-- Independent draws over equal-size finite coordinates and a separate target
give a Cartesian product whose cardinality factors. -/
theorem uniform_product_card (n w targets : ℕ) :
    Fintype.card ((Fin n → Fin w) × Fin targets) = w ^ n * targets := by
  simp

/-- Adjacent equal-size Johnson vertices differ by one removed and one inserted entry. -/
theorem johnson_single_exchange {α : Type*} [DecidableEq α] (a b : Finset α)
    (hr : a.card = b.card) :
    (a ∩ b).card + 1 = a.card ↔ (a \ b).card = 1 ∧ (b \ a).card = 1 := by
  have ha := Finset.card_sdiff_add_card_inter a b
  have hb := Finset.card_sdiff_add_card_inter b a
  rw [Finset.inter_comm b a] at hb
  omega

/-- The fraction of uniform size-`r` lists that contain a given leaf entry. -/
theorem leaf_containment {α : Type*} [DecidableEq α] (entries : Finset α)
    {x : α} (hx : x ∈ entries) {r : ℕ} (hr : 0 < r) (hle : r ≤ entries.card) :
    (((entries.powersetCard r).filter (fun a => x ∈ a)).card : ℝ) /
      ((entries.powersetCard r).card : ℝ) = (r : ℝ) / (entries.card : ℝ) := by
  have hc := Finset.card_filter_powersetCard_subset {x} entries r
    (Finset.singleton_subset_iff.mpr hx) (by simpa using (Nat.succ_le_of_lt hr))
  simp only [Finset.card_singleton, Finset.singleton_subset_iff] at hc
  rw [hc, Finset.card_powersetCard]
  have hchoose : (entries.card.choose r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hle).ne'
  have hcard : (entries.card : ℝ) ≠ 0 := by
    exact_mod_cast (hr.trans_le hle).ne'
  apply (div_eq_div_iff hchoose hcard).2
  have hmul := Nat.add_one_mul_choose_eq (entries.card - 1) (r - 1)
  rw [Nat.sub_add_cancel (hr.trans_le hle), Nat.sub_add_cancel hr] at hmul
  exact_mod_cast (mul_comm _ _).trans (hmul.trans (mul_comm _ _))

/-- For independently drawn equal-width leaf lists, the fixed represented solution
is present with the product of the one-list containment probabilities. -/
theorem independent_leaf_mass {α : Type*} [DecidableEq α]
    (B r k : ℕ) (entries : Fin k → Finset α) (entry : Fin k → α)
    (hw : ∀ j, (entries j).card = B) (hm : ∀ j, entry j ∈ entries j)
    (hr : 0 < r) (hle : r ≤ B) :
    (∏ j : Fin k, ((((entries j).powersetCard r).filter
      (fun a => entry j ∈ a)).card : ℝ) / (((entries j).powersetCard r).card : ℝ)) =
      ((r : ℝ) / (B : ℝ)) ^ k := by
  calc
    _ = ∏ _ : Fin k, (r : ℝ) / (B : ℝ) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [leaf_containment (entries j) (hm j) hr (by simpa only [hw] using hle), hw]
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Qatlib.Concepts.JoinWalk.LeafSampling
