/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DegenerateQ19.MainResults.EchelonDecode
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Field-operation bound for syndrome Gaussian elimination

[DegenerateQ19], Section 3.1, gives a cubic bound for the dense
elimination implementation of the reliability-ordered pivot scan.
The count below includes tests of the indexed pivot-row flags and
the binary field operations on all entries of the augmented matrix.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DegenerateQ19.MainResults

variable {I R : Type*} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]

/-- The counted pivot search tests at most one entry at each visited row. -/
theorem echelon_next_row_tests (rows : List R) (work : EchelonWork R I) (i : I) :
    (echelonNext rows work i).rowTests = work.rowTests +
      (probeEchelonRows (echelonProbe work i) rows).2 := by
  cases h : (probeEchelonRows (echelonProbe work i) rows).1 <;>
    simp [echelonNext, h, markEchelonPivot]

/-- A step adds one block of augmented field operations exactly when
it occupies a new pivot row. -/
theorem echelon_next_field_ops (rows : List R) (work : EchelonWork R I) (i : I) :
    (echelonNext rows work i).fieldOps + work.occupied.card * echelonPivotOps R I =
      work.fieldOps + (echelonNext rows work i).occupied.card * echelonPivotOps R I := by
  cases h : (probeEchelonRows (echelonProbe work i) rows).1 with
  | none => simp [echelonNext, h]
  | some p =>
    have hnew := (echelon_probe_some rows work i p h).1
    simp [echelonNext, h, markEchelonPivot, Finset.card_insert_of_notMem hnew, Nat.add_mul]
    omega

/-- Inspection counts are bounded by one complete row scan per column. -/
theorem echelon_scan_row_tests (rows : List R) (order : List I) (work : EchelonWork R I) :
    (echelonScan rows order work).rowTests ≤ work.rowTests + order.length * rows.length := by
  induction order generalizing work with
  | nil => simp [echelonScan]
  | cons i rest ih =>
    change (echelonScan rows rest (echelonNext rows work i)).rowTests ≤ _
    have ht := ih (echelonNext rows work i)
    rw [echelon_next_row_tests] at ht
    have hprobe := probe_echelon_rows_cost (echelonProbe work i) rows
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- The total field-operation count charges exactly one operation block
per newly occupied row, regardless of the number of skipped columns. -/
theorem echelon_scan_field_ops (rows : List R) (order : List I) (work : EchelonWork R I) :
    (echelonScan rows order work).fieldOps + work.occupied.card * echelonPivotOps R I =
      work.fieldOps + (echelonScan rows order work).occupied.card * echelonPivotOps R I := by
  induction order generalizing work with
  | nil => rfl
  | cons i rest ih =>
    change (echelonScan rows rest (echelonNext rows work i)).fieldOps + _ =
      work.fieldOps + (echelonScan rows rest (echelonNext rows work i)).occupied.card * _
    have hn := echelon_next_field_ops rows work i
    have hr := ih (echelonNext rows work i)
    omega

/-- The actual elimination on a dense input already arranged in
reliability order. -/
def denseEchelon {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (s : Bits (Fin m)) :
    EchelonWork (Fin m) (Fin n) :=
  echelonScan (List.finRange m) (List.finRange n) (echelonStart H s)

/-- On an `m` by `n` augmented system, at most `mn` row tests and
`2m(m-1)(n+1)` field operations are charged. -/
theorem dense_echelon_cost {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (s : Bits (Fin m)) :
    (denseEchelon H s).rowTests ≤ m * n ∧
      (denseEchelon H s).fieldOps ≤ 2 * m * (m - 1) * (n + 1) := by
  constructor
  · simpa [denseEchelon, echelonStart, Nat.mul_comm] using
      echelon_scan_row_tests (List.finRange m) (List.finRange n) (echelonStart H s)
  · have h := echelon_scan_field_ops (List.finRange m) (List.finRange n) (echelonStart H s)
    have he : (denseEchelon H s).fieldOps =
        (denseEchelon H s).occupied.card * echelonPivotOps (Fin m) (Fin n) := by
      simpa [denseEchelon, echelonStart] using h
    have hc : (denseEchelon H s).occupied.card ≤ m := by
      simpa using Finset.card_le_univ (denseEchelon H s).occupied
    rw [he]
    calc
      _ ≤ m * echelonPivotOps (Fin m) (Fin n) := Nat.mul_le_mul_right _ hc
      _ = _ := by simp [echelonPivotOps]; ring

/-- With at most one row per input bit, the operation count of the
Gaussian scan is bounded by a cubic in the input length. -/
theorem dense_echelon_cubic {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (s : Bits (Fin m)) (hmn : m ≤ n) :
    (denseEchelon H s).rowTests + (denseEchelon H s).fieldOps ≤ 3 * (n + 1)^3 := by
  obtain ⟨ht, hf⟩ := dense_echelon_cost H s
  have hm : m ≤ n + 1 := Nat.le_trans hmn (Nat.le_succ n)
  have hp : m - 1 ≤ n + 1 := Nat.le_trans (Nat.sub_le m 1) hm
  have hsq : (n + 1) * (n + 1) ≤ (n + 1)^3 := by simp [pow_succ]
  calc
    _ ≤ m * n + 2 * m * (m - 1) * (n + 1) := Nat.add_le_add ht hf
    _ ≤ (n + 1) * (n + 1) + 2 * (n + 1) * (n + 1) * (n + 1) :=
      Nat.add_le_add (Nat.mul_le_mul hm (Nat.le_succ n))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hp))
    _ ≤ (n + 1)^3 + 2 * (n + 1) * (n + 1) * (n + 1) := Nat.add_le_add_right hsq _
    _ = _ := by ring

end Qatlib.Papers.DegenerateQ19.MainResults
