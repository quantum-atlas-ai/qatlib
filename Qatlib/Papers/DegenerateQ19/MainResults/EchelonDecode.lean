/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DegenerateQ19.MainResults.EchelonScan

@[expose] public section

/-!
# Reading the systematic syndrome solution from Gaussian pivots

[DegenerateQ19], Section 3.1, Eqs. (10) and (11), solve the
transformed syndrome using the unit pivot columns. Subtract the
syndrome of the hard decision before elimination, and add the
resulting pivot-only correction to that decision.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.DegenerateQ19.MainResults

variable {I R : Type*}

/-- Read the given vector at a column's pivot row,
and put zero in each nonpivot position. -/
def readEchelonRhs (work : EchelonWork R I) (rhs : Bits R) : Bits I :=
  fun i => match work.rowFor i with
    | none => 0
    | some p => rhs p

variable [Fintype I] [DecidableEq I] [DecidableEq R]

/-- A selected pivot row of a pivot-supported vector isolates precisely
the corresponding input coefficient. -/
theorem echelon_row_isolates (H : Matrix R I (ZMod 2)) (s : Bits R) (work : EchelonWork R I)
    (hwork : EchelonInvariant H s work) (x : Bits I) (hx : PivotSupported work.pivots x)
    (i : I) (p : R) (hi : work.rowFor i = some p) :
    work.matrix.mulVec x p = x i := by
  have hcell (j : I) (q : R) (hj : work.rowFor j = some q) :
      work.matrix p j = (Pi.single q (1 : ZMod 2) : Bits R) p := by
    have he := (hwork.marked j q hj).2.2
    rw [columnSyndrome, Matrix.mulVec_single_one] at he
    exact congrFun he p
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp [hcell i p hi]
  · intro j _ hj
    by_cases hm : j ∈ work.pivots
    · obtain ⟨q, hq⟩ := hwork.assigned j hm
      have hne : p ≠ q := by
        intro he
        subst q
        exact hj (hwork.uniqueRow j i p hq hi)
      rw [hcell j q hq, Pi.single_eq_of_ne hne, zero_mul]
    · simp [hx j hm]
  · simp

/-- Reading the recorded pivots returns any pivot-supported solution
of a system with the reduced check matrix. -/
theorem read_echelon_rhs_eq (H : Matrix R I (ZMod 2)) (s rhs : Bits R) (work : EchelonWork R I)
    (hwork : EchelonInvariant H s work) (x : Bits I) (hx : PivotSupported work.pivots x)
    (hs : work.matrix.mulVec x = rhs) : readEchelonRhs work rhs = x := by
  funext i
  cases h : work.rowFor i with
  | none =>
    have hi : i ∉ work.pivots := by
      intro hm
      obtain ⟨r, hr⟩ := hwork.assigned i hm
      simp [h] at hr
    simpa [readEchelonRhs, h] using (hx i hi).symm
  | some p =>
    have hp := echelon_row_isolates H s work hwork x hx i p h
    rw [hs] at hp
    simpa [readEchelonRhs, h] using hp

variable [Fintype R]

/-- Solve the augmented system by elimination followed by direct pivot reads. -/
def echelonSolve (H : Matrix R I (ZMod 2)) (s : Bits R) (rows : List R) (order : List I) : Bits I :=
  let work := echelonScan rows order (echelonStart H s)
  readEchelonRhs work work.rhs

/-- For any feasible right-hand side, elimination returns a supported
solution of the original, untransformed syndrome equation. -/
theorem echelon_solve_spec (H : Matrix R I (ZMod 2)) (s : Bits R) (hs : s ∈ Set.range H.mulVec)
    (rows : List R) (order : List I) (hrows : ∀ r, r ∈ rows) (horder : ∀ i, i ∈ order) :
    PivotSupported (greedyPivots H order ∅) (echelonSolve H s rows order) ∧
      H.mulVec (echelonSolve H s rows order) = s := by
  let work := echelonScan rows order (echelonStart H s)
  have hw := echelon_scan_spec H s rows hrows order _ (echelon_start_invariant H s)
  obtain ⟨x, hx, he⟩ := (greedy_pivots_basis H order horder).spans s hs
  have hp : PivotSupported work.pivots x := by rw [show work.pivots = _ from hw.2]; exact hx
  have hr : readEchelonRhs work work.rhs = x :=
    read_echelon_rhs_eq H s work.rhs work hw.1 x hp ((hw.1.sameSystem x).mpr he)
  change PivotSupported (greedyPivots H order ∅) (readEchelonRhs work work.rhs) ∧
    H.mulVec (readEchelonRhs work work.rhs) = s
  rw [hr]
  exact ⟨hx, he⟩

/-- Order-zero syndrome decoding using the concrete elimination scan. -/
def echelonDecode (H : Matrix R I (ZMod 2)) (s : Bits R) (hard : Bits I)
    (rows : List R) (order : List I) : Bits I :=
  echelonSolve H (s - H.mulVec hard) rows order + hard

/-- Concrete elimination gives the same order-zero decoder as systematic encoding
on the greedy information set. -/
theorem echelon_decode_eq_order_zero (H : Matrix R I (ZMod 2)) (s : Bits R) (hard : Bits I)
    (hs : s ∈ Set.range H.mulVec)
    (rows : List R) (order : List I) (hrows : ∀ r, r ∈ rows) (horder : ∀ i, i ∈ order) :
    echelonDecode H s hard rows order =
      syndromeEncode H (greedyPivots H order ∅) (greedy_pivots_basis H order horder) s hs hard := by
  have hr : s - H.mulVec hard ∈ Set.range H.mulVec := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨x - hard, by rw [Matrix.mulVec_sub, hx]⟩
  have hsolve := echelon_solve_spec H (s - H.mulVec hard) hr rows order hrows horder
  apply (syndrome_encode_iff H _ (greedy_pivots_basis H order horder) s hs hard _).mp
  constructor
  · rw [echelonDecode, Matrix.mulVec_add, hsolve.2, sub_add_cancel]
  · intro i hi
    simp [echelonDecode, hsolve.1 i hi]

end Qatlib.Papers.DegenerateQ19.MainResults
