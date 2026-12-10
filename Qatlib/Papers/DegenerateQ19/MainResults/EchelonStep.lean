/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DegenerateQ19.MainResults.GreedyPivots
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# A binary Gaussian pivot step

[DegenerateQ19], Section 3.1, Eq. (10), uses Gaussian elimination
in reliability order. Each selected column is reduced to a unit
column by adding the pivot row at positions with nonzero entries.
The same invertible row operation transforms the syndrome.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.DegenerateQ19.MainResults

variable {I R : Type*} [DecidableEq R]

private theorem add_self_binary (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- At each nonpivot row, add the pivot value exactly when the
corresponding entry in the selected column is nonzero. -/
def echelonRow (column : Bits R) (pivot : R) (x : Bits R) : Bits R :=
  fun r => if r = pivot then x r else x r + column r * x pivot

/-- Applying the same binary row operation twice gives the original vector. -/
theorem echelon_row_involutive (column : Bits R) (pivot : R) :
    Function.Involutive (echelonRow column pivot) := by
  intro x
  funext r
  by_cases hr : r = pivot
  · simp [echelonRow, hr]
  · simp [echelonRow, hr, add_assoc, add_self_binary]

/-- When the pivot coordinate is zero the row operation does nothing. -/
theorem echelon_row_eq_self (column : Bits R) (pivot : R) (x : Bits R)
    (hx : x pivot = 0) : echelonRow column pivot x = x := by
  funext r
  by_cases hr : r = pivot <;> simp [echelonRow, hr, hx]

/-- Apply the binary row operation to every column of the check matrix. -/
def echelonMatrix (H : Matrix R I (ZMod 2)) (i : I) (pivot : R) : Matrix R I (ZMod 2) :=
  fun r j => echelonRow (H.col i) pivot (H.col j) r

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Evaluating a transformed matrix gives the same result as transforming
the original syndrome, including for a nonzero right-hand side. -/
theorem echelon_matrix_mulVec (H : Matrix R I (ZMod 2)) (i : I) (pivot : R) (x : Bits I) :
    (echelonMatrix H i pivot).mulVec x = echelonRow (H.col i) pivot (H.mulVec x) := by
  funext r
  by_cases hr : r = pivot
  · simp [echelonMatrix, echelonRow, hr, Matrix.mulVec, dotProduct]
  · simp only [echelonMatrix, Matrix.mulVec, dotProduct, echelonRow, ite_eq_right hr, Matrix.col_apply,
      add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

/-- Row operations preserve the dependence test for any collection of columns. -/
theorem echelon_column_in_span_iff (H : Matrix R I (ZMod 2)) (i : I) (pivot : R)
    (pivots : Finset I) (j : I) :
    InPivotSpan (echelonMatrix H i pivot) pivots (columnSyndrome (echelonMatrix H i pivot) j) ↔
      InPivotSpan H pivots (columnSyndrome H j) := by
  unfold InPivotSpan columnSyndrome
  simp only [echelon_matrix_mulVec]
  exact exists_congr fun x => and_congr_right fun _ =>
    (echelon_row_involutive (H.col i) pivot).injective.eq_iff

/-- The selected column becomes a unit column when its pivot entry is one. -/
theorem echelon_unit_column (H : Matrix R I (ZMod 2)) (i : I) (pivot : R)
    (h : H pivot i = 1) :
    columnSyndrome (echelonMatrix H i pivot) i = Pi.single pivot 1 := by
  rw [columnSyndrome, Matrix.mulVec_single_one]
  funext r
  by_cases hr : r = pivot
  · subst r
    simp [echelonMatrix, echelonRow, h]
  · simp [echelonMatrix, echelonRow, hr, h, add_self_binary]

omit [DecidableEq I] in
/-- Once the occupied row coordinates span the previously selected columns,
clearing at a fresh row preserves that span exactly. -/
theorem echelon_existing_span (H : Matrix R I (ZMod 2)) (i : I) (pivot : R)
    (pivots : Finset I) (occupied : Finset R) (hfresh : pivot ∉ occupied)
    (hspan : ∀ s, InPivotSpan H pivots s ↔ PivotSupported occupied s) (s : Bits R) :
    InPivotSpan (echelonMatrix H i pivot) pivots s ↔ PivotSupported occupied s := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hs := (hspan (H.mulVec x)).mp ⟨x, hx, rfl⟩
    rwa [echelon_matrix_mulVec, echelon_row_eq_self _ _ _ (hs pivot hfresh)]
  · intro hs
    obtain ⟨x, hx, he⟩ := (hspan s).mpr hs
    refine ⟨x, hx, ?_⟩
    rw [echelon_matrix_mulVec, he, echelon_row_eq_self _ _ _ (hs pivot hfresh)]

/-- Adjoining a unit column adjoins exactly the corresponding supported
coordinate to the previous span. -/
theorem insert_unit_span (M : Matrix R I (ZMod 2)) (i : I) (pivot : R)
    (pivots : Finset I) (occupied : Finset R)
    (hunit : columnSyndrome M i = Pi.single pivot 1)
    (hspan : ∀ s, InPivotSpan M pivots s ↔ PivotSupported occupied s) (s : Bits R) :
    InPivotSpan M (insert i pivots) s ↔ PivotSupported (insert pivot occupied) s := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    let z := x - x i • Pi.single i (1 : ZMod 2)
    have hz : PivotSupported pivots z := by
      intro j hj
      by_cases he : j = i
      · subst j
        simp [z]
      · simp [z, Pi.single_eq_of_ne he, hx j (by simp [he, hj])]
    have hM := (hspan (M.mulVec z)).mp ⟨z, hz, rfl⟩
    have he : x = z + x i • Pi.single i (1 : ZMod 2) := (sub_add_cancel _ _).symm
    intro r hr
    rw [congrArg M.mulVec he, Matrix.mulVec_add, Matrix.mulVec_smul]
    change (M.mulVec z + x i • columnSyndrome M i) r = 0
    rw [hunit]
    have hne : r ≠ pivot := fun hh => hr (hh ▸ Finset.mem_insert_self _ _)
    have hnot : r ∉ occupied := fun h => hr (Finset.mem_insert_of_mem h)
    simp [hM r hnot, Pi.single_eq_of_ne hne]
  · intro hs
    let z := s - s pivot • Pi.single pivot (1 : ZMod 2)
    have hz : PivotSupported occupied z := by
      intro r hr
      by_cases he : r = pivot
      · subst r
        simp [z]
      · simp [z, Pi.single_eq_of_ne he, hs r (by simp [he, hr])]
    obtain ⟨x, hx, he⟩ := (hspan z).mpr hz
    refine ⟨x + s pivot • Pi.single i (1 : ZMod 2), ?_, ?_⟩
    · intro j hj
      have hne : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      have hnot : j ∉ pivots := fun h => hj (Finset.mem_insert_of_mem h)
      simp [hx j hnot, Pi.single_eq_of_ne hne]
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, he]
      change z + s pivot • columnSyndrome M i = s
      rw [hunit, sub_add_cancel]

end Qatlib.Papers.DegenerateQ19.MainResults
