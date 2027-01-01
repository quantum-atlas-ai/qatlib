/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six.Exact
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Odd
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact two-layer maximum on every ring of length at least six

Section IV reports a numerical value of 5/6 per edge. A single
algebraic condition on θ gives explicit feasible angles realizing
this value on all the rings in the noncolliding regime.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Real SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (hn : 6 ≤ Fintype.card V)
include hd hc hn

/-- The displayed angles achieve the exact two-layer objective on
the original unscaled MaxCut instance, independent of the ring size. -/
theorem depth_two_mean {θ : ℝ} (h : Six.cubic (cos (2*θ)) = 0) :
    (Graph.instanceOf G).mean (Six.beta θ) (Six.gamma θ) = Fintype.card V * (5/6:ℝ) := by
  rw [mean_path hd hc hn,Six.path_five_sixths h]

/-- The maximum over the four physical angles is five sixths per
edge for every connected two-regular graph with at least six vertices. -/
theorem depth_two_maximum :
    Optimization.maximum (Graph.instanceOf G) 2 = Fintype.card V * (5/6:ℝ) := by
  obtain ⟨θ,hθ,h⟩ := Six.angle_exists
  have he := maximum_of_path hd hc (by decide : 0 < 2) hn (Six.allowed hθ)
    (by change pathValue (Six.beta θ) (Six.gamma θ) = _; rw [Six.path_five_sixths h]; norm_num)
  rw [he]
  push_cast
  ring

/-- On even rings this value is five sixths of the true optimum. -/
theorem depth_two_even (he : Even (Fintype.card V)) :
    Optimization.maximum (Graph.instanceOf G) 2 =
      Optimization.best (Graph.instanceOf G) * (5/6:ℝ) := by
  rw [depth_two_maximum hd hc hn,best_eq hd hc,ite_eq_left he]

/-- The same expectation is at least five sixths of every feasible cut. -/
theorem depth_two_comparison (x : V → Bool) :
    Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.cut G.edgeFinset x * (5/6:ℝ) ≤
      Optimization.maximum (Graph.instanceOf G) 2 := by
  rw [depth_two_maximum hd hc hn]
  have h := (optimum hd hc).2 (Set.mem_range_self x)
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  refine h.trans ?_
  split
  · exact le_rfl
  · exact sub_le_self _ zero_le_one

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
