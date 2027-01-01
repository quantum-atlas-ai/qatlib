/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.Operators
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The clause operator and the centered shift in (5)–(6)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Physical

variable {n : ℕ}

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable (A : E3Instance n)

/-- The local satisfaction observable of a present equation in (5). -/
def projector (p : ↥(presentTriples A)) : Matrix (Basis n) (Basis n) ℂ :=
  (1/2 : ℂ) • ((1 : Matrix (Basis n) (Basis n) ℂ) + (A.d p.val : ℂ) •
    (Zop p.val.first * Zop p.val.second * Zop p.val.third))

/-- It is the very predicate used by the phase gate of the compiled program. -/
theorem equation5 (p : ↥(presentTriples A)) :
    projector A p = driver ((clauses A).score p) := by
  have hx : A.d p.val ≠ 0 := (Finset.mem_filter.mp p.property).2
  ext x y
  by_cases h : x = y
  · subst y
    have he := congrArg (fun a : ℝ => (a:ℂ)) (A.clause_term_eq x p.val)
    simp only [ite_eq_left hx] at he
    by_cases hs : A.ClauseSat x p.val
    · simp [projector,Matrix.diagonal_mul_diagonal,Zop,clauses,
        Qatlib.Papers.QAOAOrig14.MainResults.Clauses.score,driver,hs] at he ⊢
      simp only [← mul_assoc] at he ⊢
      rw [he]
      ring
    · simp [projector,Matrix.diagonal_mul_diagonal,Zop,clauses,
        Qatlib.Papers.QAOAOrig14.MainResults.Clauses.score,driver,hs] at he ⊢
      simp only [← mul_assoc] at he ⊢
      rw [he]
      ring
  · simp [projector,Zop,diagonal_mul_diagonal,driver,h]

/-- The additive constant removed to pass from (5) to (6) is scalar,
hence no bit-dependent phase is lost. -/
theorem uncentered : driver (clauses A).cost =
    Cmat A + ((A.numEquations:ℂ) / 2) • (1 : Matrix (Basis n) (Basis n) ℂ) := by
  rw [C_eq]
  ext x y
  by_cases h : x = y
  · subst y
    simp [driver,shift]
  · simp [driver,h]

end Qatlib.Papers.QAOABddOcc14.MainResults.Physical
