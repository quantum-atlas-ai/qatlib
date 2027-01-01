/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparsePowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Short weighted paths dominated by a common free adjacency

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Pointwise domination by three times a real matrix with nonnegative
entries. This allows the modified edges in the communication protocol. -/
def Dominated (K B : Matrix V V ℂ) :=
  (∀ i j, (B i j).im = 0) ∧ ∀ i j, ‖K i j‖ ≤ 3*(B i j).re

omit [Fintype V] [DecidableEq V] in
/-- The reference matrix is entrywise nonnegative on the real axis. -/
theorem Dominated.positive {K : Matrix V V ℂ} (h : Dominated K B) (i j : V) :
    0 ≤ (B i j).re := by linarith [h.2 i j,norm_nonneg (K i j)]

/-- Multiplication by K at each step costs at most a factor of three.
This compares paths before any projection or cancellation. -/
theorem Dominated.power {K : Matrix V V ℂ} (h : Dominated K B) (k : ℕ) (i j : V) :
    ‖(K^k) i j‖ ≤ 3^k*((B^k) i j).re := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero,Matrix.one_apply,one_mul]
    split <;> simp
  | succ k ih =>
    rw [pow_succ',pow_succ' B,Matrix.mul_apply,Matrix.mul_apply,Complex.re_sum,
      Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [norm_mul,Complex.mul_re,h.1,zero_mul,sub_zero]
    refine (mul_le_mul (h.2 i v) (ih v) (norm_nonneg _)
      (mul_nonneg (by norm_num) (h.positive _ _))).trans_eq ?_
    rw [pow_succ]
    ring

/-- Basis columns are the propagated marked states. -/
theorem apply_column (H : Matrix V V ℂ) (i j : V) : op H (ket j) i = H i j := by
  rw [at_vertex,mulVec,dotProduct]
  simp [ket_at,mul_ite]

/-- The same domination controls the full Hilbert-space norm of each
evolved column of the matrix power. -/
theorem Dominated.column {K : Matrix V V ℂ} (h : Dominated K B) (k : ℕ) (j : V) :
    ‖op (K^k) (ket j)‖ ≤ 3^k*‖op (B^k) (ket j)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [apply_column,apply_column,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((h.power k i j).trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
      (by positivity))) _

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
