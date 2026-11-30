/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Auxiliary products and finite HAM dependency counts

A pair of grid coordinates stores the product of two deformation vectors.
A single lifted matrix row contracts that product to the pointwise
quadratic term. Finite grade labels give the exact variable count, and
triangular dependency sets bound the union of row supports.
-/

@[expose] public section

namespace Qatlib.Concepts.HomotopyLift.AuxProduct

open Matrix
open scoped BigOperators

variable {I R : Type*} [CommSemiring R]

/-- The auxiliary product variable stores the two grid coordinates separately. -/
def productVariable (u v : I → R) : I × I → R :=
  fun pair => u pair.1 * v pair.2

/-- The row on the product grid applies the two operators and takes their common output index. -/
def quadraticLift (L M : Matrix I I R) : Matrix I (I × I) R :=
  Matrix.of fun i pair => L i pair.1 * M i pair.2

/-- Applying the lifted linear row to the product variable gives the original quadratic term. -/
theorem quadratic_lift_product [Fintype I] (L M : Matrix I I R) (u v : I → R) (i : I) :
    (quadraticLift L M *ᵥ productVariable u v) i = (L *ᵥ u) i * (M *ᵥ v) i := by
  change (∑ pair : I × I, (L i pair.1 * M i pair.2) * (u pair.1 * v pair.2)) =
    (∑ a : I, L i a * u a) * (∑ b : I, M i b * v b)
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The finite quadratic coefficient at order `l` is the sum of the auxiliary
linear rows indexed by the two complementary deformation orders. -/
theorem quadratic_lift_convolution [Fintype I] (L M : Matrix I I R) (u : ℕ → I → R)
    (l : ℕ) (i : I) :
    (∑ j ∈ Finset.range (l + 1), (quadraticLift L M *ᵥ productVariable (u j) (u (l - j))) i) =
      ∑ j ∈ Finset.range (l + 1), (L *ᵥ u j) i * (M *ᵥ u (l - j)) i := by
  simp only [quadratic_lift_product]

/-- One output variable and, at each order, one label for each subset of its order slots. -/
abbrev AuxiliaryLabels (m : ℕ) := Option (Σ j : Fin (m + 1), Finset (Fin j.val))

/-- The order-label family has exactly `2^(m + 1)` variables. -/
theorem auxiliary_label_count (m : ℕ) : Fintype.card (AuxiliaryLabels m) = 2 ^ (m + 1) := by
  have h (n : ℕ) : 1 + ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc, ih, pow_succ]
      omega
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_finset, Fintype.card_fin, Fin.sum_univ_eq_sum_range]
  rw [Nat.add_comm]
  exact h (m + 1)

/-- At depth `n`, the row dependency labelled `r` can use its first `r+1` splits. -/
def rowDependencies (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range n).sigma fun r => Finset.range (r + 1)

/-- The triangular dependency count at depth `n` is `n(n+1)/2`. -/
theorem row_dependencies_card (n : ℕ) : (rowDependencies n).card = n * (n + 1) / 2 := by
  rw [rowDependencies, Finset.card_sigma]
  simp only [Finset.card_range]
  have he : (∑ i ∈ Finset.range (n + 1), i) = ∑ i ∈ Finset.range n, (i + 1) := by
    rw [Finset.sum_range_succ']
    simp
  rw [← he, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

/-- The output support of a row is bounded by the union of the supports of
its triangularly indexed terms. Shared nonzero columns are counted once. -/
theorem triangular_row_sparsity [Fintype I] [DecidableEq I] [DecidableEq R]
    (m i s : ℕ) (term : (Σ _ : ℕ, ℕ) → I → R)
    (hs : ∀ d ∈ rowDependencies (m - i), (Finset.univ.filter fun j => term d j ≠ 0).card ≤ s) :
    (Finset.univ.filter fun j => (∑ d ∈ rowDependencies (m - i), term d j) ≠ 0).card ≤
      ((m - i) * (m - i + 1) / 2) * s := by
  let deps := rowDependencies (m - i)
  let support := fun d => Finset.univ.filter fun j => term d j ≠ 0
  have hsub : (Finset.univ.filter fun j => (∑ d ∈ deps, term d j) ≠ 0) ⊆
      deps.biUnion support := by
    intro j hj
    by_contra hn
    apply (Finset.mem_filter.mp hj).2
    apply Finset.sum_eq_zero
    intro d hd
    by_contra hne
    exact hn (Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
  rw [← row_dependencies_card]
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul deps support s hs)

end Qatlib.Concepts.HomotopyLift.AuxProduct
