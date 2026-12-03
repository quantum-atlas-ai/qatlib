/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module


public import Qatlib.Papers.StarDecompSim10.MainResults.StarSupport
public import Qatlib.Papers.QAOABddOcc14.MainResults.Aggregate
public import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Parity

@[expose] public section


/-! # Nonempty consumers for the recovered closed source support -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.ClosedSupport

open scoped BigOperators
open Qatlib.Papers.StarDecompSim10.MainResults.ForestDecomposition
open Qatlib.Papers.StarDecompSim10.ForestColors
open Qatlib.Papers.StarDecompSim10.MainResults
open Qatlib.Papers.QAOABddOcc14.MainResults
open Qatlib.Papers.QAOABddOcc14.MainResults

/-- A two-vertex oracle listing one genuine edge. -/
def pairOrb : SparseOrb 2 1 where
  nbr x _ := some (if x = 0 then 1 else 0)
  nbr_symm := by
    intro x i y h
    refine ⟨0, ?_⟩
    fin_cases x <;> fin_cases y <;> simp_all
  nbr_row_inj := by
    intro x i j y _ _
    exact Subsingleton.elim i j

/-- The oracle lists precisely the complete graph on two vertices. -/
theorem pairLists : ListsGraph pairOrb (⊤ : SimpleGraph (Fin 2)) := by
  constructor
  · intro x i y h
    fin_cases x <;> fin_cases y <;> simp_all [pairOrb]
  · intro x y h
    refine ⟨0, ?_⟩
    fin_cases x <;> fin_cases y <;> simp_all [pairOrb]

/-- A complex edge weight exercises both orientations without vanishing. -/
def pairWeight (x y : Fin 2) : ℂ :=
  if x = y then 0 else if x = 0 then Complex.I else -Complex.I

/-- The selected mask retains a non-real, nonzero entry. -/
theorem maskComplex : piece pairOrb pairWeight 0 0 0 1 = Complex.I := by
  have he : edgeColor pairOrb 0 1 = some 0 :=
    (edgeColor_eq_some_iff pairOrb (by decide : (0 : Fin 2) < 1) 0).mpr rfl
  have hr : parent pairOrb 0 0 = none := by simp [parent, pairOrb]
  simp [piece, he, starColor, logStar, colorAt, refineVal, hr, bitVal, pairWeight]

/-- An unselected mask removes that same non-real edge. -/
theorem maskExcluded : piece pairOrb pairWeight 0 1 0 1 = 0 := by
  have hr : parent pairOrb 0 0 = none := by simp [parent, pairOrb]
  simp [piece, starColor, logStar, colorAt, refineVal, hr, bitVal]

/-- The support theorem applies to an actual nonempty galaxy mask. -/
theorem pairGalaxy : IsGalaxy (piece pairOrb pairWeight 0 0) :=
  pieceGalaxy pairOrb pairLists pairWeight 0 0

/-- Its support centers agree on the actual nonzero complex edge. -/
theorem pairCenters : ctr pairOrb 0 0 0 = ctr pairOrb 0 0 1 := by
  have hn : piece pairOrb pairWeight 0 0 0 1 ≠ 0 := by
    rw [maskComplex]
    exact Complex.I_ne_zero
  exact (pieceSupport pairOrb pairLists pairWeight 0 0 0 1 hn).1

/-- The query-set bound has a concrete finite consumer. -/
theorem pairQueries :
    (incQuerySet pairOrb 0 1).card +
      (reach (parent pairOrb 0) (logStar 2 + 1) 1).card ≤ 2 + (logStar 2 + 2) :=
  pieceQueries pairOrb 0 1

/-- The unique ordered triple on three variables. -/
def triple3 : Triple 3 := ⟨(0, 1, 2), by decide⟩

/-- A genuinely nonempty Max-E3LIN2 instance, using the public instance model. -/
def oneClause : E3Instance 3 where
  d _ := 1
  dval _ := Or.inr (Or.inr rfl)

/-- There is exactly one ordered triple on three variables. -/
theorem triples3 : (Finset.univ : Finset (Triple 3)) = {triple3} := by decide

/-- The recovered present-clause count is nonzero on the explicit instance. -/
theorem clauseCount : oneClause.numEquations = 1 := by
  rw [presentCount]
  simp [presentTriples, oneClause, triples3]

/-- A nonzero cubic coefficient family for the polynomial consumer. -/
def cubicCoeff (_p : Triple 3) (j : ℕ) : ℝ := if j = 3 then 2 else 0

/-- The cubic family meets the exact coefficient representation premise. -/
theorem cubicRep (p : Triple 3) (γ : ℝ) :
    2 * γ ^ 3 = ∑ j ∈ Finset.range (3 + 1), cubicCoeff p j * γ ^ j := by
  norm_num [cubicCoeff, Finset.sum_range_succ]

/-- The nonempty aggregate polynomial is evaluated through the recovered theorem. -/
theorem cubicValue : aggPoly oneClause (fun _ γ => 2 * γ ^ 3) 2 = 16 := by
  rw [polySum oneClause (fun _ γ => 2 * γ ^ 3) cubicCoeff 3 cubicRep]
  norm_num [aggCoeff, presentTriples, oneClause, triples3, cubicCoeff,
    Finset.sum_range_succ]

/-- Nonzero aggregate coefficients satisfy the inherited support theorem. -/
theorem cubicSupport : Odd 3 ∧ 3 ≤ 3 ∧ 3 ≤ 3 := by
  apply coeffSupport oneClause cubicCoeff 3
  · intro p j hj
    have h : j = 3 := by
      by_contra hn
      exact hj (by simp [cubicCoeff, hn])
    subst j
    norm_num
  · norm_num [aggCoeff, presentTriples, oneClause, triples3, cubicCoeff]

/-- The remainder estimate has a satisfiable consumer on a nonempty instance. -/
theorem zeroRemainder : |aggRemainder oneClause (fun _ _ => 0) 0| ≤ 0 := by
  have h := remainderBound oneClause 1 (fun _ _ => 0) 1 0 (by
    intro p _
    simp [clauseExpr])
  simpa using h

end QatlibTests.ClosedSupport
