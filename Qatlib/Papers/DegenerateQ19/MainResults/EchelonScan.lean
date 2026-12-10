/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DegenerateQ19.MainResults.EchelonStep

@[expose] public section

/-!
# Reliability-ordered Gaussian elimination for syndrome OSD

[DegenerateQ19], Section 3.1, implements the pivot selection in
Algorithm 1 by elimination. A column is skipped exactly when every
unoccupied entry is zero. Otherwise the scan uses a fresh row to
make that column a unit column and applies the same operation to
the right-hand side.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DegenerateQ19.MainResults

variable {I R : Type*}

/-- Find the first successful row and count the tested rows. -/
def probeEchelonRows (test : R → Bool) : List R → Option R × ℕ
  | [] => (none, 0)
  | r :: rest =>
    if test r then (some r, 1) else
      let next := probeEchelonRows test rest
      (next.1, next.2 + 1)

/-- The counted row search returns the same first row as list search. -/
theorem probe_echelon_rows_result (test : R → Bool) (rows : List R) :
    (probeEchelonRows test rows).1 = rows.find? test := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    by_cases h : test r <;> simp [probeEchelonRows, h, ih]

/-- At most one row test per input row is charged. -/
theorem probe_echelon_rows_cost (test : R → Bool) (rows : List R) :
    (probeEchelonRows test rows).2 ≤ rows.length := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons r rest ih =>
    by_cases h : test r
    · simp [probeEchelonRows, h]
    · simpa [probeEchelonRows, h] using Nat.succ_le_succ ih

/-- Matrix and syndrome after a sequence of pivots, with the occupied rows,
the selected columns, and the counts of row tests and field operations. -/
structure EchelonWork (R I : Type*) where
  matrix : Matrix R I (ZMod 2)
  rhs : Bits R
  occupied : Finset R
  pivots : Finset I
  rowFor : I → Option R
  rowTests : ℕ
  fieldOps : ℕ

/-- Start with the unmodified augmented system and no pivots. -/
def echelonStart (H : Matrix R I (ZMod 2)) (s : Bits R) : EchelonWork R I :=
  ⟨H, s, ∅, ∅, fun _ => none, 0, 0⟩

variable [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]

/-- A usable pivot row is new and has a nonzero entry in the candidate column. -/
def echelonProbe (work : EchelonWork R I) (i : I) (p : R) : Bool :=
  decide (p ∉ work.occupied ∧ work.matrix p i ≠ 0)

/-- Each nonpivot row has one addition and one multiplication per entry of the
augmented system, including the right-hand side. -/
def echelonPivotOps (R I : Type*) [Fintype R] [Fintype I] : ℕ :=
  2 * (Fintype.card R - 1) * (Fintype.card I + 1)

/-- Insert the fresh pivot and do the associated augmented row operation. -/
def markEchelonPivot (work : EchelonWork R I) (i : I) (p : R) : EchelonWork R I :=
  { work with
    matrix := echelonMatrix work.matrix i p
    rhs := echelonRow (work.matrix.col i) p work.rhs
    occupied := insert p work.occupied
    pivots := insert i work.pivots
    rowFor := fun j => if j = i then some p else work.rowFor j
    fieldOps := work.fieldOps + echelonPivotOps R I }

/-- Search the rows of one column and perform one elimination step when
the search finds an eligible row. -/
def echelonNext (rows : List R) (work : EchelonWork R I) (i : I) : EchelonWork R I :=
  let probe := probeEchelonRows (echelonProbe work i) rows
  let updated := { work with rowTests := work.rowTests + probe.2 }
  match probe.1 with
  | none => updated
  | some p => markEchelonPivot updated i p

/-- Traverse the candidate columns once in their supplied reliability order. -/
def echelonScan (rows : List R) (order : List I) (work : EchelonWork R I) : EchelonWork R I :=
  order.foldl (echelonNext rows) work

/-- The cleared system has the same solutions and column-dependence tests
as the input system. Its selected columns are distinct unit vectors. -/
structure EchelonInvariant (H : Matrix R I (ZMod 2)) (s : Bits R) (work : EchelonWork R I) : Prop where
  span : ∀ v, InPivotSpan work.matrix work.pivots v ↔ PivotSupported work.occupied v
  sameTest : ∀ pivots j, InPivotSpan work.matrix pivots (columnSyndrome work.matrix j) ↔
    InPivotSpan H pivots (columnSyndrome H j)
  sameSystem : ∀ x, work.matrix.mulVec x = work.rhs ↔ H.mulVec x = s
  marked : ∀ j p, work.rowFor j = some p → j ∈ work.pivots ∧ p ∈ work.occupied ∧
    columnSyndrome work.matrix j = Pi.single p 1
  assigned : ∀ j ∈ work.pivots, ∃ p, work.rowFor j = some p
  uniqueRow : ∀ i j p, work.rowFor i = some p → work.rowFor j = some p → i = j

omit [Fintype R] in
/-- The initial augmented system satisfies the elimination invariant. -/
theorem echelon_start_invariant (H : Matrix R I (ZMod 2)) (s : Bits R) :
    EchelonInvariant H s (echelonStart H s) := by
  refine ⟨?_, fun _ _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨x, hx, rfl⟩
      have he : x = 0 := funext fun j => hx j (by simp [echelonStart])
      simp [echelonStart, he, PivotSupported]
    · intro hv
      have he : v = 0 := funext fun r => hv r (by simp [echelonStart])
      exact ⟨0, by simp [PivotSupported], by simp [he]⟩
  · intro j p hp
    simp [echelonStart] at hp
  · intro j hj
    simp [echelonStart] at hj
  · intro i j p hp
    simp [echelonStart] at hp

omit [Fintype R] in
/-- In the cleared system a column belongs to the span of the selected
columns exactly when the pivot search does not find a fresh row. -/
theorem echelon_probe_none_iff (H : Matrix R I (ZMod 2)) (s : Bits R)
    (rows : List R) (hrows : ∀ r, r ∈ rows) (work : EchelonWork R I) (i : I)
    (hwork : EchelonInvariant H s work) :
    (probeEchelonRows (echelonProbe work i) rows).1 = none ↔
      InPivotSpan H work.pivots (columnSyndrome H i) := by
  rw [probe_echelon_rows_result, List.find?_eq_none, ← hwork.sameTest, hwork.span]
  simp only [echelonProbe, columnSyndrome, Matrix.mulVec_single_one, Matrix.col_apply,
    PivotSupported]
  constructor
  · intro h r hr
    by_contra hz
    exact h r (hrows r) (decide_eq_true ⟨hr, hz⟩)
  · intro h r _ hr
    exact (of_decide_eq_true hr).2 (h r (of_decide_eq_true hr).1)

omit [Fintype R] [Fintype I] [DecidableEq I] in
/-- A located pivot is fresh and its check-matrix entry is one. -/
theorem echelon_probe_some (rows : List R) (work : EchelonWork R I) (i : I) (p : R)
    (h : (probeEchelonRows (echelonProbe work i) rows).1 = some p) :
    p ∉ work.occupied ∧ work.matrix p i = 1 := by
  rw [probe_echelon_rows_result] at h
  have htrue : echelonProbe work i p = true := List.find?_some h
  have hp : p ∉ work.occupied ∧ work.matrix p i ≠ 0 := of_decide_eq_true htrue
  refine ⟨hp.1, ?_⟩
  generalize hb : work.matrix p i = b at hp ⊢
  fin_cases b
  · exact (hp.2 rfl).elim
  · exact rfl

/-- Adding a fresh Gaussian pivot preserves the system and establishes
the unit-column invariant for the enlarged pivot set. -/
theorem mark_echelon_invariant (H : Matrix R I (ZMod 2)) (s : Bits R)
    (work : EchelonWork R I) (i : I) (p : R)
    (hwork : EchelonInvariant H s work) (hfresh : p ∉ work.occupied)
    (hentry : work.matrix p i = 1) :
    EchelonInvariant H s (markEchelonPivot work i p) := by
  have hunit := echelon_unit_column work.matrix i p hentry
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact insert_unit_span _ i p _ _ hunit
      (echelon_existing_span _ _ _ _ _ hfresh hwork.span) v
  · intro pivots j
    exact (echelon_column_in_span_iff work.matrix i p pivots j).trans (hwork.sameTest pivots j)
  · intro x
    change (echelonMatrix work.matrix i p).mulVec x =
      echelonRow (work.matrix.col i) p work.rhs ↔ _
    rw [echelon_matrix_mulVec]
    exact ((echelon_row_involutive (work.matrix.col i) p).injective.eq_iff).trans (hwork.sameSystem x)
  · intro j r hj
    by_cases hij : j = i
    · subst j
      have he : p = r := by simpa [markEchelonPivot] using hj
      subst r
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, hunit⟩
    · have hprev : work.rowFor j = some r := by simpa [markEchelonPivot, hij] using hj
      obtain ⟨hpivot, hrow, hcol⟩ := hwork.marked j r hprev
      have hne : p ≠ r := fun h => hfresh (h.symm ▸ hrow)
      have hcol' : work.matrix.col j = Pi.single r 1 := by
        simpa only [columnSyndrome, Matrix.mulVec_single_one] using hcol
      have hz : work.matrix.col j p = 0 := by rw [hcol', Pi.single_eq_of_ne hne]
      refine ⟨Finset.mem_insert_of_mem hpivot, Finset.mem_insert_of_mem hrow, ?_⟩
      change columnSyndrome (echelonMatrix work.matrix i p) j = _
      rw [columnSyndrome, Matrix.mulVec_single_one]
      change echelonRow (work.matrix.col i) p (work.matrix.col j) = _
      rw [echelon_row_eq_self _ _ _ hz, hcol']
  · intro j hj
    change j ∈ insert i work.pivots at hj
    rcases Finset.mem_insert.mp hj with he | hprev
    · subst j
      exact ⟨p, by simp [markEchelonPivot]⟩
    · by_cases he : j = i
      · subst j
        exact ⟨p, by simp [markEchelonPivot]⟩
      · obtain ⟨r, hr⟩ := hwork.assigned j hprev
        exact ⟨r, by simpa [markEchelonPivot, he] using hr⟩
  · intro a b r ha hb
    by_cases hai : a = i
    · subst a
      have hr : p = r := by simpa [markEchelonPivot] using ha
      subst r
      by_contra hne
      have hb' : work.rowFor b = some p := by simpa [markEchelonPivot, Ne.symm hne] using hb
      exact hfresh (hwork.marked b p hb').2.1
    · by_cases hbi : b = i
      · subst b
        have hr : p = r := by simpa [markEchelonPivot] using hb
        subst r
        have ha' : work.rowFor a = some p := by simpa [markEchelonPivot, hai] using ha
        exact (hfresh (hwork.marked a p ha').2.1).elim
      · exact hwork.uniqueRow a b r
          (by simpa [markEchelonPivot, hai] using ha) (by simpa [markEchelonPivot, hbi] using hb)

/-- A concrete pivot search realizes one step of the abstract reliability-ordered
greedy algorithm, and it preserves the augmented-system invariant. -/
theorem echelon_next_spec (H : Matrix R I (ZMod 2)) (s : Bits R) (rows : List R)
    (hrows : ∀ r, r ∈ rows) (work : EchelonWork R I) (i : I) (hwork : EchelonInvariant H s work) :
    EchelonInvariant H s (echelonNext rows work i) ∧
      (echelonNext rows work i).pivots = addPivot H work.pivots i := by
  let counted := probeEchelonRows (echelonProbe work i) rows
  let updated := { work with rowTests := work.rowTests + counted.2 }
  have hupdated : EchelonInvariant H s updated :=
    ⟨hwork.span, hwork.sameTest, hwork.sameSystem, hwork.marked, hwork.assigned, hwork.uniqueRow⟩
  cases hq : counted.1 with
  | none =>
    have hdep := (echelon_probe_none_iff H s rows hrows work i hwork).mp hq
    have he : echelonNext rows work i = updated := by
      change (match counted.1 with | none => updated | some p => markEchelonPivot updated i p) = _
      rw [hq]
    rw [he]
    exact ⟨hupdated, by simp [addPivot, hdep, updated]⟩
  | some p =>
    obtain ⟨hfresh, hentry⟩ := echelon_probe_some rows work i p hq
    have hind : ¬InPivotSpan H work.pivots (columnSyndrome H i) := by
      intro h
      have hn : counted.1 = none := (echelon_probe_none_iff H s rows hrows work i hwork).mpr h
      simp [hq] at hn
    have he : echelonNext rows work i = markEchelonPivot updated i p := by
      change (match counted.1 with | none => updated | some p => markEchelonPivot updated i p) = _
      rw [hq]
    rw [he]
    exact ⟨mark_echelon_invariant H s updated i p hupdated hfresh hentry,
      by simp [markEchelonPivot, addPivot, hind, updated]⟩

/-- The complete elimination scan picks exactly the abstract greedy pivots
and preserves the input syndrome equation. -/
theorem echelon_scan_spec (H : Matrix R I (ZMod 2)) (s : Bits R) (rows : List R)
    (hrows : ∀ r, r ∈ rows) (order : List I) (work : EchelonWork R I)
    (hwork : EchelonInvariant H s work) :
    EchelonInvariant H s (echelonScan rows order work) ∧
      (echelonScan rows order work).pivots = greedyPivots H order work.pivots := by
  induction order generalizing work with
  | nil => exact ⟨hwork, rfl⟩
  | cons i rest ih =>
    have hnext := echelon_next_spec H s rows hrows work i hwork
    obtain ⟨hs, hp⟩ := ih (echelonNext rows work i) hnext.1
    exact ⟨hs, hp.trans (congrArg (greedyPivots H rest) hnext.2)⟩

end Qatlib.Papers.DegenerateQ19.MainResults
