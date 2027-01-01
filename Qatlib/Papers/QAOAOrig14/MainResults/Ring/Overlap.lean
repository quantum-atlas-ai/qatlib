/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.OptimalStrings
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Blocks
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Exponentially small overlap with the optimal ring strings

The one-layer state of Section VI has mean cut 3N/4. The selected
disjoint edge tests have joint mean (7/8)^floor(N/4). Every
optimal string passes their product test at level at least 1/2,
including on odd rings where one edge may be missed.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Matrix Graph Optimization
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (hn : 4 ≤ Fintype.card V)
include hd hc hn

/-- Total mass of all optimal output strings at any angles attaining
the one-layer value, including the explicit pair from Section IV. -/
theorem optimal_probability (β γ : Fin 1 → ℝ)
    (hm : (instanceOf G).mean β γ = Fintype.card V * (3/4:ℝ)) :
    (∑ x with cut G.edgeFinset x = best (instanceOf G), (distribution β γ G).prob x) ≤
      2 * (7/8:ℝ)^(Fintype.card V / 4) := by
  obtain ⟨u,v,ha,hs⟩ := separated_edges hd hc
  let f := fun i => weight s(u i,v i)
  let P := distribution β γ G
  let test := fun x => ∏ i, f i x
  have he : P.expect test = (7/8:ℝ)^(Fintype.card V / 4) := by
    have hw := (independent_product β γ f (fun i => sitesAt G 1 (u i) (v i))
      (fun i => weight_support β γ (ha i)) hs Finset.univ).2
    have hw' (i) : P.expect (f i) = 7/8 := weight_seven_eighths hd hc hn β γ hm (ha i)
    refine hw.trans ?_
    rw [Finset.prod_congr rfl (fun i _ => hw' i)]
    simp [div_pow]
  rw [← he,FinDist.expect,Finset.mul_sum,Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ => ?_
  change (if cut G.edgeFinset x = best (instanceOf G) then P.prob x else 0) ≤
    2 * (P.prob x * test x)
  rw [mul_left_comm]
  split
  · next hx =>
    exact le_mul_of_one_le_right (P.nonneg _) (optimal_test hd hc ha hs x hx)
  · exact mul_nonneg (P.nonneg _) (mul_nonneg (by norm_num)
      (Finset.prod_nonneg fun _ _ => (weight_range _ _).1))

/-- Squared norm of the projection of the actual ket onto the entire
optimal solution subspace. -/
theorem optimal_overlap (β γ : Fin 1 → ℝ)
    (hm : (instanceOf G).mean β γ = Fintype.card V * (3/4:ℝ)) :
    (∑ x with cut G.edgeFinset x = best (instanceOf G),
      ‖state β γ (cut G.edgeFinset) x‖ ^ 2) ≤
      2 * (7/8:ℝ)^(Fintype.card V / 4) := by
  have h := optimal_probability hd hc hn β γ hm
  simpa only [distribution,Sampling.law,instance_cost,probability] using h

/-- Explicit depth-one angles giving both a three-quarter mean cut
and the Section VI exponential overlap bound. -/
theorem high_mean_small_overlap :
    let β := OneStep.single (Real.pi/8)
    let γ := OneStep.single (Real.pi/4)
    (instanceOf G).mean β γ = Fintype.card V * (3/4:ℝ) ∧
    (∑ x with cut G.edgeFinset x = best (instanceOf G),
      ‖state β γ (cut G.edgeFinset) x‖ ^ 2) ≤
      2 * (7/8:ℝ)^(Fintype.card V / 4) :=
  ⟨depth_one_mean hd hc hn,optimal_overlap hd hc hn _ _ (depth_one_mean hd hc hn)⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
