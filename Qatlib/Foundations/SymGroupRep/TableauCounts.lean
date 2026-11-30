/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Extension.Linear
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Order.Preorder.Finite

/-!
# Standard Young tableaux and one-row hook lengths

A standard tableau is a bijective numbering of the cells that strictly preserves
the coordinatewise order. A linear extension constructs one for every shape.
For a one-row shape we compute both the number of tableaux and the product of
the actual hook lengths, including the empty row. The general hook-length
formula and the comparison with Specht dimension are separate results.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Foundations.SymGroupRep

/-- A bijective labeling increasing along rows and columns of a Young diagram. -/
abbrev StandardYoungTableau (shape : YoungDiagram) :=
  {t : ↥shape.cells ≃ Fin shape.card // StrictMono t}

noncomputable instance (shape : YoungDiagram) : Fintype (StandardYoungTableau shape) :=
  Fintype.ofFinite _

/-- A standard tableau exists for every shape by extending the cell order to a linear order. -/
noncomputable def standardTableau (shape : YoungDiagram) : StandardYoungTableau shape := by
  classical
  let e : ↥shape.cells ≃ LinearExtension ↥shape.cells := Equiv.refl _
  letI : Fintype (LinearExtension ↥shape.cells) := Fintype.ofEquiv _ e
  have hcard : Fintype.card (LinearExtension ↥shape.cells) = shape.card :=
    (Fintype.card_congr e).symm.trans (Fintype.card_coe shape.cells)
  let order := (Fintype.orderIsoFinOfCardEq (LinearExtension ↥shape.cells) hcard).symm
  have he : StrictMono e :=
    (toLinearExtension (α := ↥shape.cells)).monotone.strictMono_of_injective e.injective
  exact ⟨e.trans order.toEquiv, order.strictMono.comp he⟩

/-- A diagram with totally ordered cells has exactly one standard tableau. -/
theorem standardYoungTableau_card_eq_one_of_total (shape : YoungDiagram)
    (htotal : ∀ a b : ↥shape.cells, a ≤ b ∨ b ≤ a) : Fintype.card (StandardYoungTableau shape) = 1 := by
  let t := standardTableau shape
  have hinv : StrictMono t.val.symm := by
    intro a b hab
    rcases htotal (t.val.symm a) (t.val.symm b) with h | h
    · exact lt_of_le_of_ne h (fun he => hab.ne (t.val.symm.injective he))
    · have hr := t.property.monotone h
      exact (hab.not_ge (by simpa using hr)).elim
  let unique : Unique (StandardYoungTableau shape) :=
    { default := t
      uniq := fun u => by
        apply Subtype.ext
        apply Equiv.ext
        intro c
        have hfix := (u.property.comp hinv).apply_eq (x := t.val c)
        simpa using hfix }
  exact @Fintype.card_unique _ unique _

/-- The Young diagram with cells in row zero and the first `n` columns. -/
def singleRow (n : ℕ) : YoungDiagram where
  cells := {0} ×ˢ Finset.range n
  isLowerSet := by
    intro b a hab hb
    change b ∈ ({0} ×ˢ Finset.range n) at hb
    change a ∈ ({0} ×ˢ Finset.range n)
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hb ⊢
    exact ⟨Nat.eq_zero_of_le_zero (hb.1 ▸ hab.1), hab.2.trans_lt hb.2⟩

/-- The first coordinate is zero and the second coordinate is below the row length. -/
theorem mem_singleRow {n : ℕ} {c : ℕ × ℕ} :
    c ∈ singleRow n ↔ c.1 = 0 ∧ c.2 < n := by
  change c ∈ ({0} ×ˢ Finset.range n) ↔ _
  simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range]

/-- A one-row diagram with `n` columns has `n` cells. -/
theorem card_singleRow (n : ℕ) : (singleRow n).card = n := by
  change ({0} ×ˢ Finset.range n).card = n
  simp only [Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]

/-- A one-row diagram admits exactly one standard tableau. -/
theorem standardYoungTableau_card_singleRow (n : ℕ) :
    Fintype.card (StandardYoungTableau (singleRow n)) = 1 := by
  apply standardYoungTableau_card_eq_one_of_total
  intro a b
  have ha := (mem_singleRow.mp (YoungDiagram.mem_cells a.val |>.mp a.property)).1
  have hb := (mem_singleRow.mp (YoungDiagram.mem_cells b.val |>.mp b.property)).1
  rcases le_total a.val.2 b.val.2 with h | h
  · exact Or.inl ⟨by rw [ha, hb], h⟩
  · exact Or.inr ⟨by rw [ha, hb], h⟩

/-- The number of cells weakly right plus the number strictly below a box. -/
def hookLength (shape : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (shape.rowLen c.1 - c.2) + (shape.colLen c.2 - (c.1 + 1))

/-- Every cell in the diagram has a positive hook length. -/
theorem hookLength_pos (shape : YoungDiagram) {i j : ℕ} (h : (i, j) ∈ shape) :
    0 < hookLength shape (i, j) := by
  have hr := YoungDiagram.mem_iff_lt_rowLen.mp h
  change 0 < (shape.rowLen i - j) + (shape.colLen j - (i + 1))
  omega

/-- In a one-row diagram the hook at column `j` runs to the end of the row. -/
theorem hookLength_singleRow (n j : ℕ) (hj : j < n) :
    hookLength (singleRow n) (0, j) = n - j := by
  have hr : (singleRow n).row 0 = (singleRow n).cells := by
    apply Finset.ext
    intro c
    simp only [YoungDiagram.mem_row_iff, YoungDiagram.mem_cells, mem_singleRow]
    exact ⟨And.left, fun h => ⟨h, h.1⟩⟩
  have hc : (singleRow n).col j = {(0, j)} := by
    apply Finset.ext
    intro c
    simp only [YoungDiagram.mem_col_iff, mem_singleRow, Finset.mem_singleton, Prod.ext_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hj⟩, h.2⟩⟩
  simp [hookLength, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card, hr, hc,
    card_singleRow]

/-- The hook product of a one-row diagram is the factorial of the row length. -/
theorem prod_hookLength_singleRow (n : ℕ) :
    ∏ c ∈ (singleRow n).cells, hookLength (singleRow n) c = n.factorial := by
  change (∏ c ∈ {0} ×ˢ Finset.range n, hookLength (singleRow n) c) = _
  rw [Finset.prod_product, Finset.prod_singleton]
  calc
    _ = ∏ j ∈ Finset.range n, ((n - 1 - j) + 1) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [hookLength_singleRow n j hj']
      omega
    _ = ∏ j ∈ Finset.range n, (j + 1) := Finset.prod_range_reflect (fun j => j + 1) n
    _ = n.factorial := Finset.prod_range_add_one_eq_factorial n

/-- For a one-row diagram the factorial divided by the hook product counts tableaux. -/
theorem hook_length_formula_singleRow (n : ℕ) :
    Fintype.card (StandardYoungTableau (singleRow n)) =
      (singleRow n).card.factorial /
        ∏ c ∈ (singleRow n).cells, hookLength (singleRow n) c := by
  rw [standardYoungTableau_card_singleRow, card_singleRow, prod_hookLength_singleRow,
    Nat.div_self (Nat.factorial_pos n)]

end Qatlib.Foundations.SymGroupRep
