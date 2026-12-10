/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DegenerateQ19.MainResults.SyndromeBasis
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The greedy pivot scan of syndrome OSD

[DegenerateQ19], Section 3.1, Algorithm 1, scans columns in increasing
reliability and adds exactly those outside the span of the pivots so
far. The scan yields a systematic basis when the order visits each
column. The span test here specifies exact linear dependence.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

namespace Qatlib.Papers.DegenerateQ19.MainResults

variable {I R : Type*} [Fintype I] [DecidableEq I]

/-- The syndrome of a single unit coordinate. -/
def columnSyndrome (H : Matrix R I (ZMod 2)) (i : I) : Bits R :=
  H.mulVec (Pi.single i 1)

/-- The syndromes reachable by changing only pivot coordinates. -/
def InPivotSpan (H : Matrix R I (ZMod 2)) (pivots : Finset I) (s : Bits R) : Prop :=
  ∃ x, PivotSupported pivots x ∧ H.mulVec x = s

/-- The pivots give independent syndrome columns. -/
def PivotIndependent (H : Matrix R I (ZMod 2)) (pivots : Finset I) : Prop :=
  ∀ x, PivotSupported pivots x → H.mulVec x = 0 → x = 0

/-- Add a pivot precisely when its column is outside the current pivot span. -/
noncomputable def addPivot (H : Matrix R I (ZMod 2)) (pivots : Finset I) (i : I) : Finset I :=
  if InPivotSpan H pivots (columnSyndrome H i) then pivots else insert i pivots

/-- Scan the supplied column order, allowing a previously visited prefix of pivots. -/
noncomputable def greedyPivots (H : Matrix R I (ZMod 2)) (order : List I)
    (pivots : Finset I) : Finset I :=
  order.foldl (addPivot H) pivots

omit [DecidableEq I] in
/-- Enlarging the pivot set preserves every previously attainable residual. -/
theorem in_pivot_span_mono {H : Matrix R I (ZMod 2)} {p q : Finset I} {s : Bits R}
    (hpq : p ⊆ q) (hs : InPivotSpan H p s) : InPivotSpan H q s := by
  obtain ⟨x, hx, hsyn⟩ := hs
  exact ⟨x, fun i hi => hx i (fun h => hi (hpq h)), hsyn⟩

/-- The span contains the syndrome column of every pivot. -/
theorem pivot_column_mem (H : Matrix R I (ZMod 2)) {pivots : Finset I} {i : I}
    (hi : i ∈ pivots) : InPivotSpan H pivots (columnSyndrome H i) := by
  refine ⟨Pi.single i 1, ?_, rfl⟩
  intro j hj
  apply Pi.single_eq_of_ne
  intro he
  apply hj
  simpa only [he] using hi

/-- Adding a column outside the span preserves independence. -/
theorem insert_independent (H : Matrix R I (ZMod 2)) (pivots : Finset I) (i : I)
    (hp : PivotIndependent H pivots)
    (hnew : ¬ InPivotSpan H pivots (columnSyndrome H i)) :
    PivotIndependent H (insert i pivots) := by
  intro x hx hz
  have hzero : x i = 0 := by
    by_contra h
    have hone : x i = 1 := by
      generalize he : x i = b at h ⊢
      fin_cases b
      · exact (h rfl).elim
      · rfl
    let y := Pi.single i (1 : ZMod 2) - x
    have hy : PivotSupported pivots y := by
      intro j hj
      by_cases he : j = i
      · subst j
        simp [y, hone]
      · have hj' : j ∉ insert i pivots := by simp [he, hj]
        simp [y, Pi.single_eq_of_ne he, hx j hj']
    apply hnew
    refine ⟨y, hy, ?_⟩
    rw [show y = Pi.single i (1 : ZMod 2) - x from rfl, Matrix.mulVec_sub, hz, sub_zero]
    rfl
  refine hp x (fun j hj => ?_) hz
  by_cases he : j = i
  · simpa only [he] using hzero
  · exact hx j (by simp [he, hj])

/-- A pivot scan preserves the independence of the starting pivots. -/
theorem greedy_pivots_independent (H : Matrix R I (ZMod 2)) (order : List I)
    (pivots : Finset I) (h : PivotIndependent H pivots) :
    PivotIndependent H (greedyPivots H order pivots) := by
  induction order generalizing pivots with
  | nil => exact h
  | cons i rest ih =>
    change PivotIndependent H (greedyPivots H rest (addPivot H pivots i))
    apply ih
    unfold addPivot
    split
    · exact h
    · exact insert_independent H pivots i h (by assumption)

/-- A pivot scan never removes an earlier pivot. -/
theorem subset_greedy_pivots (H : Matrix R I (ZMod 2)) (order : List I) (pivots : Finset I) :
    pivots ⊆ greedyPivots H order pivots := by
  induction order generalizing pivots with
  | nil => exact Finset.Subset.rfl
  | cons i rest ih =>
    change pivots ⊆ greedyPivots H rest (addPivot H pivots i)
    have hs : pivots ⊆ addPivot H pivots i := by
      unfold addPivot
      split
      · exact Finset.Subset.rfl
      · exact Finset.subset_insert _ _
    exact hs.trans (ih (addPivot H pivots i))

/-- Every column tested by a scan belongs to the final pivot span. -/
theorem visited_column_in_span (H : Matrix R I (ZMod 2)) (order : List I)
    (pivots : Finset I) (i : I) (hi : i ∈ order) :
    InPivotSpan H (greedyPivots H order pivots) (columnSyndrome H i) := by
  induction order generalizing pivots with
  | nil => simp at hi
  | cons j rest ih =>
    change InPivotSpan H (greedyPivots H rest (addPivot H pivots j)) (columnSyndrome H i)
    rcases List.mem_cons.mp hi with he | hi
    · subst j
      apply in_pivot_span_mono (subset_greedy_pivots H rest (addPivot H pivots i))
      unfold addPivot
      split
      · assumption
      · exact pivot_column_mem H (Finset.mem_insert_self i pivots)
    · exact ih (addPivot H pivots j) hi

/-- If every column can be made by pivot changes, so can every feasible syndrome. -/
theorem spans_from_columns (H : Matrix R I (ZMod 2)) (pivots : Finset I)
    (h : ∀ i, InPivotSpan H pivots (columnSyndrome H i)) :
    ∀ s ∈ Set.range H.mulVec, InPivotSpan H pivots s := by
  choose coeff hsupport hcolumn using h
  rintro s ⟨x, rfl⟩
  let y := ∑ i, x i • coeff i
  refine ⟨y, ?_, ?_⟩
  · intro j hj
    simp [y, Finset.sum_apply, hsupport _ j hj]
  · let unitVec (i : I) : Bits I := Pi.single i 1
    have hx : (∑ i, x i • unitVec i) = x := by
      funext j
      simp [unitVec, Finset.sum_apply, Pi.single_apply]
    have hsum (a : I → Bits I) :
        H.mulVec (∑ i, x i • a i) = ∑ i, x i • H.mulVec (a i) := by
      have aux (u : Finset I) : H.mulVec (∑ i ∈ u, x i • a i) =
          ∑ i ∈ u, x i • H.mulVec (a i) := by
        induction u using Finset.induction_on with
        | empty => simp
        | insert i u hi ih =>
          simp [Finset.sum_insert hi, Matrix.mulVec_add, Matrix.mulVec_smul, ih]
      exact aux Finset.univ
    calc
      H.mulVec y = ∑ i, x i • H.mulVec (coeff i) := hsum coeff
      _ = ∑ i, x i • H.mulVec (unitVec i) := by
        simp only [hcolumn, columnSyndrome, unitVec]
      _ = H.mulVec (∑ i, x i • unitVec i) := (hsum unitVec).symm
      _ = H.mulVec x := by rw [hx]

/-- Scanning all the columns of the parity-check matrix yields the basis
used by syndrome OSD-0 and syndrome OSD-w. -/
theorem greedy_pivots_basis (H : Matrix R I (ZMod 2)) (order : List I)
    (h : ∀ i, i ∈ order) : SyndromeBasis H (greedyPivots H order ∅) := by
  exact ⟨spans_from_columns H _ (fun i => visited_column_in_span H order ∅ i (h i)),
    greedy_pivots_independent H order ∅ (fun x hx _ => funext fun i => hx i (by simp))⟩

end Qatlib.Papers.DegenerateQ19.MainResults
