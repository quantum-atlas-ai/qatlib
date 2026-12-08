/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ExactSat15.MainResults.OccupationReduction
import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-!
# Independent parity rows do not suffice for checking occupation

[Mandrà et al., Section III](https://arxiv.org/pdf/1512.00859v2) give an
oracle that marks exactly the satisfying assignments of the occupation
instance. Checking the exact occupation counts on just a parity-row
basis can instead mark a nonsolution in the affine search space.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.ExactSat15.MainResults

open Qatlib.Papers.ExactSat15.MainResults

/-- The four positive clauses are indexed by the vertices of a tetrahedron.
The six variables are its edges, ordered as 01, 02, 03, 12, 13, 23. -/
def tetrahedronClauses : OccupationClauses 4 6 :=
  fun a i => if (!![true, true, true, false, false, false;
    true, false, false, true, true, false;
    false, true, false, true, false, true;
    false, false, true, false, true, true] : Matrix (Fin 4) (Fin 6) Bool) a i
    then some false else none

/-- Every clause contains three literals, and every variable occurs twice. -/
theorem tetrahedron_locked :
    (∀ a : Fin 4, (∑ i : Fin 6, if (tetrahedronClauses a i).isSome then 1 else 0 : ℕ) = 3) ∧
    (∀ i : Fin 6, (∑ a : Fin 4, if (tetrahedronClauses a i).isSome then 1 else 0 : ℕ) = 2) := by
  decide

/-- The first three parity rows are independent and span the fourth parity row.
Independence follows by reading the private columns 03, 13 and 23. -/
theorem tetrahedron_parity_basis :
    let A := occupationMatrix tetrahedronClauses
    (∀ c : Fin 3 → ZMod 2, (∀ i : Fin 6, ∑ a : Fin 3, c a * A a.castSucc i = 0) → c = 0) ∧
      (∀ i : Fin 6, (∑ a : Fin 3, A a.castSucc i) = A 3 i) := by
  dsimp only
  constructor
  · intro c h
    have h₀ : c 0 = 0 := by simpa [Fin.sum_univ_three, occupationMatrix, tetrahedronClauses] using h 2
    have h₁ : c 1 = 0 := by simpa [Fin.sum_univ_three, occupationMatrix, tetrahedronClauses] using h 4
    have h₂ : c 2 = 0 := by simpa [Fin.sum_univ_three, occupationMatrix, tetrahedronClauses] using h 5
    funext a
    fin_cases a <;> assumption
  · decide

/-- Setting the three edges incident to the last vertex satisfies all four
parity equations and the first three exact-count clauses, while the last
clause has three true variables. -/
theorem tetrahedron_basis_marker_counterexample :
    ∃ x : Fin 6 → ZMod 2,
      (occupationMatrix tetrahedronClauses).mulVec x = occupationRhs tetrahedronClauses 1 ∧
      (∀ a : Fin 3, (∑ i, literalCount (tetrahedronClauses a.castSucc i) (x i)) = 1) ∧
      ¬ OccupationSatisfied tetrahedronClauses 1 x := by
  let x : Fin 6 → ZMod 2 := ![0, 0, 1, 0, 1, 1]
  refine ⟨x, funext ?_, ?_, ?_⟩
  · change ∀ a : Fin 4, (occupationMatrix tetrahedronClauses).mulVec x a =
      occupationRhs tetrahedronClauses 1 a
    decide
  · decide
  · intro h
    have hlast : (∑ i, literalCount (tetrahedronClauses 3 i) (x i)) = 3 := by decide
    have hwrong := h (3 : Fin 4)
    rw [hlast] at hwrong
    exact (by decide : (3 : ℕ) ≠ 1) hwrong

/-- Each choice of an omitted row admits the same failure. The assignment
selecting that vertex's incident edges satisfies the retained clauses and
all parity equations but fails the omitted original clause. -/
theorem tetrahedron_any_omission_counterexample (omitted : Fin 4) :
    ∃ x : Fin 6 → ZMod 2,
      (occupationMatrix tetrahedronClauses).mulVec x = occupationRhs tetrahedronClauses 1 ∧
      (∀ a : Fin 4, a ≠ omitted → (∑ i, literalCount (tetrahedronClauses a i) (x i)) = 1) ∧
      ¬ OccupationSatisfied tetrahedronClauses 1 x := by
  let x : Fin 6 → ZMod 2 := occupationMatrix tetrahedronClauses omitted
  have hparity : ∀ o a : Fin 4,
      (occupationMatrix tetrahedronClauses).mulVec (occupationMatrix tetrahedronClauses o) a =
        occupationRhs tetrahedronClauses 1 a := by decide
  have hretained : ∀ o a : Fin 4, a ≠ o →
      (∑ i, literalCount (tetrahedronClauses a i) (occupationMatrix tetrahedronClauses o i)) = 1 := by
    decide
  have hmissed : ∀ o : Fin 4,
      (∑ i, literalCount (tetrahedronClauses o i) (occupationMatrix tetrahedronClauses o i)) = 3 := by
    decide
  refine ⟨x, funext (hparity omitted), hretained omitted, ?_⟩
  intro hp
  have hwrong := hp omitted
  rw [hmissed omitted] at hwrong
  exact (by decide : (3 : ℕ) ≠ 1) hwrong

end Qatlib.Papers.ExactSat15.MainResults
