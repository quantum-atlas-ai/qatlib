/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Vertices
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Neighbor sums and the normalized adjacency bound

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- Cauchy–Schwarz in a single row. -/
theorem row_square (f : V → ℂ) (F : Finset V) :
    ‖∑ j ∈ F, f j‖^2 ≤ (F.card:ℝ) * ∑ j ∈ F, ‖f j‖^2 := by
  refine ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg (f i))).mpr
    (norm_sum_le F f)).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) (fun i => ‖f i‖)

omit [DecidableEq V] in
/-- Each vertex is counted once for each of its neighbors. -/
theorem count_rows (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    ∑ i, ∑ j ∈ G.neighborFinset i, f j = ∑ j, (G.degree j:ℝ) * f j := by
  simp only [SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ha : ∀ i, (if G.Adj i j then f j else 0) = (if G.Adj j i then f j else 0) :=
    fun i => by simp only [G.adj_comm i j]
  simp_rw [ha]
  rw [← Finset.sum_filter,← SimpleGraph.neighborFinset_eq_filter,Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree,nsmul_eq_mul]

/-- Squared column norm equals the degree, with no regularity assumption. -/
theorem column_square (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ‖op (G.adjMatrix ℂ) (ket i)‖^2 = G.degree i := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [column_at,apply_ite norm,norm_one,norm_zero,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0)]
  have ha : ∀ j, (if G.Adj j i then (1:ℝ) else 0) = (if G.Adj i j then 1 else 0) :=
    fun j => by simp only [G.adj_comm j i]
  simp_rw [ha]
  rw [← Finset.sum_filter,← SimpleGraph.neighborFinset_eq_filter,Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree,nsmul_eq_mul,mul_one]

/-- Degree controls the operator on all states, including the negative band. -/
theorem adjacency_bound (h : G.IsRegularOfDegree k) (x : EuclideanSpace ℂ V) :
    ‖op (G.adjMatrix ℂ) x‖ ≤ (k:ℝ)*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ i, (k:ℝ) * ∑ j ∈ G.neighborFinset i, ‖x j‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [at_vertex,SimpleGraph.adjMatrix_mulVec_apply]
      simpa only [SimpleGraph.card_neighborFinset_eq_degree,h.degree_eq] using
        row_square (fun j => x j) (G.neighborFinset i)
    _ = _ := by
      rw [← Finset.mul_sum,count_rows]
      simp_rw [h.degree_eq,← Finset.mul_sum]
      ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
