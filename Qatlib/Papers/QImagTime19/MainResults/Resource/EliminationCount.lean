/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.EliminationProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Arithmetic count of the elimination algorithm

For m rows and n unknowns, each pivot consumes at most m tests,
m divisions, two operations for each reduced entry including
the right-hand side, and a dot product and two final operations
to recover the leading variable. The zero-column branch needs
only the scan. Both bounds include the recursive calls.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination

open Matrix

variable {m n : ℕ}

/-- Cost for one substitution after solving for the other n variables. -/
theorem substitute_work (A : Matrix (Fin m) (Fin (n+1)) ℝ)
    (b : Fin m → ℝ) (k : Fin m) (y : Fin n → ℝ) :
    (substitute A b k y).work = 2*n + 2 := by
  simp only [substitute,Run.bind,dot_work,Fintype.card_fin]

/-- The rectangular count holds even if the input system is inconsistent. -/
theorem work (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (solve A b).work ≤ n * (2*m*n + 4*m + 2*n + 2) := by
  induction n generalizing b with
  | zero => simp [solve]
  | succ n ih =>
    have hs := pivot_work (fun i => A i 0)
    rw [solve]
    simp only [Run.bind]
    cases hp : (pivot fun i => A i 0).value with
    | none =>
      simp only
      nlinarith [ih (tail A) b]
    | some k =>
      let C : Matrix (Fin m) (Fin n) ℝ :=
        Matrix.of fun i j => A i j.succ - (A i 0 / A k 0) * A k j.succ
      let c := fun i => b i - (A i 0 / A k 0) * b k
      simp only [substitute_work, tabulate, build, reduceEntry,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      change (pivot fun i => A i 0).work +
        (m * 1 + (m * (n * 2) + (m * 2 + ((solve C c).work + (2 * n + 2))))) ≤ _
      nlinarith [ih C c]

/-- An explicit cubic bound for square systems of any rank. -/
theorem cubic (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    (solve A b).work ≤ 10 * n^3 := by
  refine (work A b).trans ?_
  cases n with
  | zero => simp
  | succ n => nlinarith [Nat.zero_le (n^2), Nat.zero_le (n^3)]

end Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination
