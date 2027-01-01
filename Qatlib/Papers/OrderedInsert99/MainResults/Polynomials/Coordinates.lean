/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Momentum.Equivalence
public import Qatlib.Papers.OrderedInsert99.MainResults.PolynomialEquivalence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial coordinates in the order of powers used in the source
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Polynomials

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset Polynomial

variable {n k j : ℕ}



/-- Equation (4.9) uses the powers in reverse order. -/
def assemble (v : Fin n → ℂ) : Polynomial ℂ :=
  ∑ i : Fin n, C (v i.rev) * X^i.val

/-- Read the position coefficients of a polynomial in decreasing order. -/
def read (n : ℕ) (P : Polynomial ℂ) (i : Fin n) : ℂ := P.coeff i.rev.val

theorem degree_bound (v : Fin n → ℂ) : (assemble v).natDegree ≤ n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  omega

theorem read_assemble (v : Fin n → ℂ) : read n (assemble v) = v := by
  ext i : 1
  rw [read, assemble, finsetSum_coeff, sum_eq_single i.rev]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right]
    exact fun he => hj (Fin.ext he.symm)
  · simp

theorem assemble_read (P : Polynomial ℂ) (hd : P.natDegree < n) :
    assemble (read n P) = P := by
  simp only [assemble, read, Fin.rev_rev]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X^i)]
  exact (P.as_sum_range_C_mul_X_pow' hd).symm

theorem reorder (v : Fin n → ℂ) : assemble v = ∑ i, C (v i) * X^i.rev.val := by
  rw [assemble, ← Equiv.sum_comp Fin.revPerm]
  simp [Fin.revPerm]

theorem dirichlet (n : ℕ) : assemble (tiDirichletVec n) = P0poly n := by
  simp only [assemble, tiDirichletVec, P0poly, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => (X:Polynomial ℂ)^i)]
  simp

theorem terminal (n : ℕ) [NeZero n] :
    assemble (Momentum.unitVector n) = X^(n-1) := by
  rw [reorder, sum_eq_single (0:Fin n)]
  · simp [Momentum.unitVector]
  · intro j _ hj
    have he : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [Momentum.unitVector, he]
  · simp

end Qatlib.Papers.OrderedInsert99.MainResults.Polynomials
