/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Connected
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Growth
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Ratio
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Interpreting “many odd loops” in Section V

Counting distinct cycles, even induced cycles, does not by itself
force a strict gain in the limiting approximation ratio. The example
is connected and cubic, with zero short supports and exponentially
many long odd cycles. Its finite ratios exceed the bipartite limit
but converge to it. A positive limiting fraction of missed edges is
a different condition, covered by `TwoLayer.strict_improvement`.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops

open Filter Topology
open scoped Classical

/-- All distinct vertex sets of chordless odd cycles of length at least seven. -/
def longSupports {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :=
  Finset.univ.filter (LongOdd G)

/-- An explicit exponential lower bound on the full census. -/
theorem many_long (r : ℕ) :
    2^(2*r+1) ≤ (longSupports (graph (2*r))).card := by
  rw [← count]
  apply Finset.card_le_card
  exact fun S h => Finset.mem_filter.mpr ⟨Finset.mem_univ S,odd_cycles ⟨r,rfl⟩ h⟩

/-- The graph family has a diverging number of long odd cycle
supports per vertex even when only induced cycles are counted. -/
theorem long_growth :
    Tendsto (fun r : ℕ => ((longSupports (graph (2*r))).card : ℝ) /
      Fintype.card (Vertex (2*r))) atTop atTop := by
  refine tendsto_atTop_mono (fun r => ?_) many_per_vertex
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [count]
  exact_mod_cast many_long r

/-- A connected family separating the finite comparison from a
strict improvement of the limit in the last paragraph of Section V.
The conclusion specifies the meaning of the cycle count explicitly. -/
theorem counterexample :
    (∀ r : ℕ, (graph (2*r)).Connected ∧ (graph (2*r)).IsRegularOfDegree 3 ∧
      ¬(graph (2*r)).IsBipartite ∧ supports (graph (2*r)) = ∅ ∧
      2^(2*r+1) ≤ (longSupports (graph (2*r))).card ∧ optimum < cutRatio (graph (2*r))) ∧
    Tendsto (fun r : ℕ => Fintype.card (Vertex (2*r))) atTop atTop ∧
    fewShort (V := fun r => Vertex (2*r)) (fun r => graph (2*r)) ∧
    Tendsto (fun r : ℕ => ((longSupports (graph (2*r))).card : ℝ) /
      Fintype.card (Vertex (2*r))) atTop atTop ∧
    Tendsto (fun r : ℕ => cutRatio (graph (2*r))) atTop (𝓝 optimum) ∧
    ¬∃ L : ℝ, optimum < L ∧
      Tendsto (fun r : ℕ => cutRatio (graph (2*r))) atTop (𝓝 L) := by
  refine ⟨fun r => ⟨connected _,regular _,not_bipartite ⟨r,rfl⟩,supports_empty _,
    many_long r,finite_gain ⟨r,rfl⟩⟩,order_growth,short_limit,long_growth,same_limit,?_⟩
  rintro ⟨L,hL,ht⟩
  exact hL.ne (tendsto_nhds_unique same_limit ht)

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops
