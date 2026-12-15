/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.List.Sort

/-!
# Young content and Jucys–Murphy elements

Contents use zero-based row and column coordinates in an actual Young diagram. The
Jucys–Murphy elements are sums of transpositions in the integral group algebra. Their
left-regular action realizes the one-row and one-column contents on explicit nonzero
vectors. General Young idempotents and the full joint spectrum are outside this file.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Foundations.SymGroupRep

/-- The content of a box is its column index minus its row index. -/
def boxContent (cell : ℕ × ℕ) : ℤ :=
  (cell.2 : ℤ) - cell.1

/-- A horizontal strip adds at most one box in each column. -/
def IsHorizontalStrip (inner outer : YoungDiagram) : Prop :=
  inner ≤ outer ∧ Set.InjOn Prod.snd (↑outer \ ↑inner : Set (ℕ × ℕ))

/-- The positions of distinct new boxes in a horizontal strip determine a strict
content inequality whenever one box lies weakly above and strictly right of the other. -/
theorem boxContent_lt_of_above_right {a b : ℕ × ℕ} (hrow : a.1 ≤ b.1)
    (hcol : b.2 < a.2) : boxContent b < boxContent a := by
  unfold boxContent
  omega

/-- A new box in a higher row of a horizontal strip has strictly greater content. -/
theorem boxContent_lt_in_horizontalStrip {inner outer : YoungDiagram}
    (h : IsHorizontalStrip inner outer) {a b : ℕ × ℕ}
    (ha : a ∉ inner) (hb : b ∈ outer) (hb' : b ∉ inner)
    (hrow : a.1 < b.1) : boxContent b < boxContent a := by
  apply boxContent_lt_of_above_right hrow.le
  by_contra! hcol
  have hc : (a.1, b.2) ∈ outer := outer.up_left_mem hrow.le le_rfl hb
  have hc' : (a.1, b.2) ∉ inner := fun hm => ha (inner.up_left_mem le_rfl hcol hm)
  have heq : (a.1, b.2) = b := h.2 ⟨hc, hc'⟩ ⟨hb, hb'⟩ rfl
  have hrows := congrArg Prod.fst heq
  exact hrow.ne hrows

/-- The total content of the boxes of a Young diagram. -/
def diagramContent (shape : YoungDiagram) : ℤ :=
  ∑ cell ∈ shape.cells, boxContent cell

/-- Enlarging a Young diagram changes its total content by the contents of the new boxes. -/
theorem diagramContent_sub {inner outer : YoungDiagram} (h : inner ≤ outer) :
    diagramContent outer - diagramContent inner =
      ∑ cell ∈ outer.cells \ inner.cells, boxContent cell := by
  have hsum := Finset.sum_sdiff (f := boxContent) (YoungDiagram.cells_subset_iff.mpr h)
  unfold diagramContent
  omega

/-- The shape with a single row of the given length. -/
def rowDiagram (n : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens [n] (by simp [List.sortedGE_iff_pairwise])

/-- A box in the first row lies in the row diagram exactly within its length. -/
@[simp] theorem first_row_mem_rowDiagram (j n : ℕ) :
    (0, j) ∈ rowDiagram n ↔ j < n := by
  simp [rowDiagram, YoungDiagram.mem_ofRowLens]

/-- The transpose of a one-row diagram has the specified first-column boxes. -/
theorem first_col_mem_transpose_rowDiagram (i n : ℕ) :
    (i, 0) ∈ (rowDiagram n).transpose ↔ i < n := by
  simp [YoungDiagram.mem_transpose]

/-- The integral group algebra of the permutations of `n` labels. -/
abbrev SymmetricGroupAlgebra (n : ℕ) :=
  MonoidAlgebra ℤ (Equiv.Perm (Fin n))

/-- The Jucys–Murphy element at label `k` sums the transpositions with earlier labels. -/
noncomputable def jucysMurphy {n : ℕ} (k : Fin n) : SymmetricGroupAlgebra n :=
  ∑ i : Fin k.val, MonoidAlgebra.single (Equiv.swap (Fin.castLE k.isLt.le i) k) 1

/-- The regular vector whose coefficient at each permutation is its character value. -/
noncomputable def characterVector {n : ℕ} (χ : Equiv.Perm (Fin n) →* ℤˣ) :
    SymmetricGroupAlgebra n :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => (χ g : ℤ))

/-- The coefficients of a regular character vector are the character values. -/
@[simp] theorem coeff_characterVector {n : ℕ} (χ : Equiv.Perm (Fin n) →* ℤˣ)
    (g : Equiv.Perm (Fin n)) : (characterVector χ).coeff g = (χ g : ℤ) := by
  rfl

/-- The coefficient at the identity shows that the regular character vector is nonzero. -/
theorem characterVector_ne_zero {n : ℕ} (χ : Equiv.Perm (Fin n) →* ℤˣ) :
    characterVector χ ≠ 0 := by
  intro h
  have h₁ := congrArg (fun x : SymmetricGroupAlgebra n => x.coeff 1) h
  simp at h₁

/-- Left multiplication by a basis permutation acts on the character vector by the
character of the inverse permutation. -/
theorem single_mul_characterVector {n : ℕ} (χ : Equiv.Perm (Fin n) →* ℤˣ)
    (g : Equiv.Perm (Fin n)) :
    MonoidAlgebra.single g 1 * characterVector χ =
      (χ g⁻¹ : ℤ) • characterVector χ := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro h
  rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_smul_apply]
  change 1 * (characterVector χ).coeff (g⁻¹ * h) =
    (χ g⁻¹ : ℤ) * (characterVector χ).coeff h
  simp only [one_mul, coeff_characterVector, map_mul, Units.val_mul]

/-- Each Jucys–Murphy element acts on the constant character vector by its one-row
content. The formula includes the empty sum at the first label. -/
theorem jucysMurphy_mul_trivial {n : ℕ} (k : Fin n) :
    jucysMurphy k * characterVector (1 : Equiv.Perm (Fin n) →* ℤˣ) =
      boxContent (0, k.val) • characterVector (1 : Equiv.Perm (Fin n) →* ℤˣ) := by
  classical
  simp [jucysMurphy, Finset.sum_mul, single_mul_characterVector, boxContent]

/-- Each Jucys–Murphy element acts on the alternating vector by its one-column content. -/
theorem jucysMurphy_mul_sign {n : ℕ} (k : Fin n) :
    jucysMurphy k * characterVector Equiv.Perm.sign =
      boxContent (k.val, 0) • characterVector Equiv.Perm.sign := by
  classical
  unfold jucysMurphy
  rw [Finset.sum_mul]
  have term (i : Fin k.val) :
      MonoidAlgebra.single (Equiv.swap (Fin.castLE k.isLt.le i) k) 1 *
          characterVector Equiv.Perm.sign =
        (-1 : ℤ) • characterVector Equiv.Perm.sign := by
    have hi : Fin.castLE k.isLt.le i ≠ k := fun h => i.isLt.ne (congrArg Fin.val h)
    rw [single_mul_characterVector, Equiv.swap_inv, Equiv.Perm.sign_swap hi]
    rfl
  simp [term, boxContent, neg_smul]

end Qatlib.Foundations.SymGroupRep
