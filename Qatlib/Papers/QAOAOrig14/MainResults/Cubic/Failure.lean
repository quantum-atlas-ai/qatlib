/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Bipartite
public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Minimum
public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Success
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A finite number of shots can miss the printed threshold

The mean guarantee in Section V cannot hold for every outcome.
On K₃,₃ even the full optimum of the depth-one expectation is below
the smallest successful integer score. This argument uses only the
mean and applies to any law realizing the actual edge formula.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic.K33

open SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

/-- The sum of the nine local edge terms. -/
def edgeSum (a : ℝ × ℝ) :=
  ∑ e ∈ graph.edgeFinset, edgeValue a.1 a.2 (commonCount graph e)

/-- Every angle pair yields nine equal terms. -/
theorem edgeSum_eq (a : ℝ × ℝ) : edgeSum a = 9 * edgeValue a.1 a.2 0 := by
  have he : (graph.edgeFinset.card:ℝ) = 9 := by
    rw [edge_number_real regular,Fintype.card_sum,Fintype.card_fin]
    norm_num
  unfold edgeSum
  rw [Finset.sum_congr rfl (g := fun _ => edgeValue a.1 a.2 0)
    (fun e h => by rw [common_zero e h]),Finset.sum_const,nsmul_eq_mul,he]

/-- The tree optimum occurs on this connected graph, whose true
optimal cut has size nine. -/
theorem best : IsGreatest (edgeSum '' angleDomain) (9 * guarantee) := by
  refine ⟨⟨_,fixed_angles_mem,?_⟩,?_⟩
  · rw [edgeSum_eq,fixed_values.1]
  rintro _ ⟨a,_,rfl⟩
  rw [edgeSum_eq]
  exact mul_le_mul_of_nonneg_left (tree_bound _ _) (by norm_num)

/-- A cut of size six meets the tolerance from page 6 but fails
the ratio from page 9, even relative to the best possible mean. -/
theorem unit_slack_insufficient :
    ∃ x, cut graph.edgeFinset x = 6 ∧
      9 * guarantee - 1 ≤ cut graph.edgeFinset x ∧
      cut graph.edgeFinset x < 0.6924 * 9 := by
  let x : Vertex → Bool := Sum.elim (fun i => decide (i ≠ 0)) (fun _ => false)
  have h : cut graph.edgeFinset x = 6 := by norm_num [cut_array,Fin.sum_univ_three,x]
  exact ⟨x,h,by linarith only [h,guarantee_bounds.2],by linarith only [h]⟩

/-- Every finite independent record has positive probability of
missing the claimed ratio at every shot, even for maximizing angles. -/
theorem finite_failure (P : FinDist (Vertex → Bool)) (a : ℝ × ℝ)
    (h : P.expect (cut graph.edgeFinset) = edgeSum a) (r : ℕ) :
    0 < P.probEvent (fun ω : Fin r → Vertex → Bool =>
      ∀ i, cut graph.edgeFinset (ω i) < 0.6924 * 9) := by
  rw [FiniteLikelihood.all_samples_mass P r (fun x => cut graph.edgeFinset x < 0.6924 * 9)]
  apply pow_pos
  have hu : P.expect (cut graph.edgeFinset) < 7 := by
    rw [h,edgeSum_eq]
    linarith only [tree_bound a.1 a.2,guarantee_bounds.2]
  have point (x : Vertex → Bool) :
      7 * P.prob x ≤ P.prob x * cut graph.edgeFinset x +
        7 * (if cut graph.edgeFinset x < 0.6924 * 9 then P.prob x else 0) := by
    split
    · have hn : 0 ≤ cut graph.edgeFinset x := by
        rw [cut_array]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
      exact le_add_of_nonneg_left (mul_nonneg (P.nonneg x) hn)
    · rename_i hx
      rw [mul_zero,add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_left ((threshold x).mp (le_of_not_gt hx)) (P.nonneg x)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun x _ => point x
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,P.sum_one] at ht
  rw [Finset.sum_filter]
  unfold FinDist.expect at hu
  linarith only [hu,ht]

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic.K33
