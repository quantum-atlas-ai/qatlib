/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Tactic

/-!
# The largest adjacency eigenvalue of the undecorated ring of layers

[Hastings2021AdiabNoSign], §5.2, joins all vertices in each of two adjacent layers.
For at least three layers of width m the adjacency matrix has largest eigenvalue
2m. At length two the two neighboring layers coincide under the printed adjacency
relation, so the largest eigenvalue is m. These statements concern the undecorated
base matrix, before attaching trees or making a query-hardness estimate.
-/

@[expose] public section

noncomputable section

namespace Qatlib.Papers.AdiabNoSign20.MainResults

/-- The matrix of the ring graph with L layers and m vertices per layer. -/
def ringBaseMatrix (L m : ℕ) : Matrix (Fin L × Fin m) (Fin L × Fin m) ℝ :=
  fun x y => (SimpleGraph.cycleGraph L).adjMatrix ℝ x.1 y.1

private theorem ring_row_sum (L m : ℕ) (x : Fin L × Fin m) :
    (∑ y, ringBaseMatrix L m x y) = (SimpleGraph.cycleGraph L).degree x.1 * (m : ℝ) := by
  have hs := (SimpleGraph.cycleGraph L).adjMatrix_mulVec_const_apply (α := ℝ)
    (v := x.1) (a := 1)
  simp only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one] at hs
  simp only [ringBaseMatrix, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hs]
  ring

private theorem ring_greatest_of_degree {L m d : ℕ} [NeZero L] [NeZero m]
    (hdeg : ∀ x : Fin L, (SimpleGraph.cycleGraph L).degree x = d) :
    IsGreatest {μ : ℝ | Module.End.HasEigenvalue (ringBaseMatrix L m).toLin' μ} ((d : ℝ) * m) := by
  constructor
  · apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ : Fin L × Fin m => (1 : ℝ))
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · ext x
      simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply,
        smul_eq_mul, hdeg] using (ring_row_sum L m x)
    · intro h
      have := congrFun h (0,0)
      norm_num at this
  · intro μ hμ
    obtain ⟨x, hx⟩ := eigenvalue_mem_ball hμ
    have hdiag : ringBaseMatrix L m x x = 0 := by simp [ringBaseMatrix]
    have hn (y : Fin L × Fin m) : 0 ≤ ringBaseMatrix L m x y := by
      simp only [ringBaseMatrix, SimpleGraph.adjMatrix_apply]
      split <;> norm_num
    rw [Metric.mem_closedBall, Real.dist_eq, hdiag, sub_zero] at hx
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hn _)] at hx
    have hall := Finset.sum_erase_add (s := Finset.univ) (ringBaseMatrix L m x) (Finset.mem_univ x)
    rw [hdiag, add_zero, ring_row_sum, hdeg] at hall
    exact (le_abs_self μ).trans (hx.trans_eq hall)

/-- With at least three layers, the largest eigenvalue of the base adjacency matrix is twice
the layer width, hence n+1 for a width of (n+1)/2 and odd n. -/
theorem ring_base_max_eigenvalue (k m : ℕ) [NeZero m] :
    IsGreatest {μ : ℝ | Module.End.HasEigenvalue (ringBaseMatrix (k + 3) m).toLin' μ} (2 * (m : ℝ)) := by
  exact ring_greatest_of_degree (d := 2) (fun _ => SimpleGraph.cycleGraph_degree_three_le)

/-- At two layers every vertex has only one neighboring layer, giving largest eigenvalue m
under the binary adjacency convention. -/
theorem two_layer_max_eigenvalue (m : ℕ) [NeZero m] :
    IsGreatest {μ : ℝ | Module.End.HasEigenvalue (ringBaseMatrix 2 m).toLin' μ} (m : ℝ) := by
  have hd (x : Fin 2) : (SimpleGraph.cycleGraph 2).degree x = 1 := by
    fin_cases x <;> decide
  simpa using ring_greatest_of_degree (m := m) hd

end Qatlib.Papers.AdiabNoSign20.MainResults
