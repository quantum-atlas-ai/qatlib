/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Edge
public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Failure
public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Repetitions
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Cubic approximation as an actual finite-record event

The decimal in Section V is a strict lower bound for the exact worst
case of the ratio calculation. Its slack pays for repetitions at the
fixed tree angles. The complete bipartite graph shows why confidence
strictly below one is material.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}

namespace OneStep


open Cubic Graph Sampling
open scoped Classical
variable {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet]

/-- The physical objective in Eq. (32), including the extra term
for every complete component. -/
theorem score_cubic (hd : G.IsRegularOfDegree 3) (γ β : ℝ) :
    (instanceOf G).mean (single β) (single γ) =
      ((S G:ℝ) + 6*K G) * edgeValue γ β 2 +
      (4*(S G:ℝ) + 3*T G) * edgeValue γ β 1 +
      (3*(Fintype.card V:ℝ)/2 - 5*S G - 3*T G - 6*K G) * edgeValue γ β 0 := by
  rw [mean_sum]
  exact sum_types hd _ (edgeValue γ β) (cubic_edge hd γ β)

/-- The original connected non-K4 case, without a hypothesis on
the objective or on its edge decomposition. -/
theorem page_nine (hd : G.IsRegularOfDegree 3) (hc : G.Connected)
    (hn : Fintype.card V ≠ 4) (γ β : ℝ) :
    (instanceOf G).mean (single β) (single γ) =
      (S G:ℝ) * edgeValue γ β 2 +
      (4*(S G:ℝ) + 3*T G) * edgeValue γ β 1 +
      (3*(Fintype.card V:ℝ)/2 - 5*S G - 3*T G) * edgeValue γ β 0 := by
  rw [mean_sum]
  exact equation32 hd hc hn _ (edgeValue γ β) (cubic_edge hd γ β)

/-- A record of r actual measurements contains a cut reaching at least
0.6924 times every feasible cut, with confidence at least 1−1/s.
The number of preparations is independent of the graph size. -/
theorem cubic_guarantee [Nonempty V] (hd : G.IsRegularOfDegree 3)
    {s : ℝ} (hs : 0 < s) {r : ℕ} (hr : 30001 * Real.log s ≤ r) :
    1 - 1/s ≤
      (law (instanceOf G) (single mixerAngle) (single costAngle)).probEvent
        (fun ω : Fin r → V → Bool =>
          ∃ i, ∀ x, 0.6924 * cut G.edgeFinset x ≤ cut G.edgeFinset (ω i)) := by
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  have hm : (Fintype.card (↥G.edgeFinset) : ℝ) = 3 * Fintype.card V / 2 := by
    rw [Fintype.card_coe]
    exact edge_number_real hd
  have hδ : (0:ℝ) < Fintype.card V / 20000 := by positivity
  have hw := success (instanceOf G) (single mixerAngle) (single costAngle) hδ hs
    (r := r) (by rw [scaled_repetitions hn hm];exact hr)
  rw [instance_cost,mean_sum] at hw
  exact ratio_event _ _ (fixed_margin hd _ (cubic_edge hd costAngle mixerAngle)) hw

/-- Even on K₃,₃ and at arbitrarily chosen one-layer angles, every
finite record length leaves positive probability of missing 0.6924. -/
theorem finite_counterexample (γ β : ℝ) (r : ℕ) :
    0 < (law (instanceOf K33.graph) (single β) (single γ)).probEvent
      (fun ω : Fin r → K33.Vertex → Bool =>
        ∀ i, cut K33.graph.edgeFinset (ω i) < 0.6924 * 9) := by
  refine K33.finite_failure _ (γ,β) ?_ r
  rw [← instance_cost,law_mean,mean_sum]
  exact Finset.sum_congr rfl (cubic_edge K33.regular γ β)

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
