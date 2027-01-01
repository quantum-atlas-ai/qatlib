/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Deficit
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Census
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict finite gain with no gain in the limit

Every edge has the tree response for every pair of angle vectors.
The exact finite ratio exceeds the tree optimum by twice that
optimum divided by the optimal cut size. This extra term vanishes.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops

open Filter Topology Graph Optimization

variable {m : ℕ}

/-- The mean of the actual depth-two circuit is exactly the tree
response per edge, before optimizing its angles. -/
theorem mean_exact (m : ℕ) (β γ : Fin 2 → ℝ) :
    (instanceOf (graph m)).mean β γ = (graph m).edgeFinset.card * response β γ := by
  have h := mean_error (regular m) β γ
  rw [supports_empty,Finset.card_empty,Nat.cast_zero,zero_mul] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- The optimized expected fraction of edges cut is the same as
the optimum of the four-parameter tree response. -/
theorem maximum_exact (m : ℕ) :
    maximum (instanceOf (graph m)) 2 = (graph m).edgeFinset.card * optimum := by
  have h := maximum_error (regular m)
  rw [supports_empty,Finset.card_empty,Nat.cast_zero,zero_mul] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

private theorem denominator (m : ℕ) : 0 < ((graph m).edgeFinset.card : ℝ) - 2 := by
  rw [edge_total]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Exact excess over the bipartite benchmark for each finite member. -/
theorem ratio_gap (ho : Odd (m+1)) :
    cutRatio (graph m) - optimum = 2 * optimum / (((graph m).edgeFinset.card : ℝ) - 2) := by
  rw [cutRatio,maximum_exact,best_exact ho]
  have hp := denominator m
  field_simp
  ring

/-- The strict finite comparison is valid for these examples. -/
theorem finite_gain (ho : Odd (m+1)) : optimum < cutRatio (graph m) := by
  rw [← sub_pos,ratio_gap ho]
  exact div_pos (mul_pos (by norm_num) optimum_pos) (denominator m)

/-- The odd-cell sequence has no exceptional short cycles at all. -/
theorem short_limit :
    fewShort (V := fun r => Vertex (2*r)) (fun r => graph (2*r)) := by
  simp only [fewShort,supports_empty,Finset.card_empty,Nat.cast_zero,zero_div]
  exact tendsto_const_nhds

/-- The maximal classical cut contains a fraction tending to one. -/
theorem classical_limit :
    Tendsto (fun r : ℕ => classical (graph (2*r))) atTop (𝓝 1) := by
  have hg : Tendsto (fun r : ℕ => ((graph (2*r)).edgeFinset.card:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro r
    rw [edge_total]
    exact_mod_cast (by omega : r ≤ 45*(2*r+1))
  have ht := ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hg).const_sub 1
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  have hp : (0:ℝ) < (graph (2*r)).edgeFinset.card := by rw [edge_total]; positivity
  change 1 - 2 / ((graph (2*r)).edgeFinset.card:ℝ) = classical (graph (2*r))
  rw [classical,best_exact (show Odd (2*r+1) from ⟨r,rfl⟩),sub_div,div_self hp.ne']

/-- Despite exponentially many odd cycles, the limiting approximation
ratio equals the same tree optimum as in the bipartite case. -/
theorem same_limit :
    Tendsto (fun r : ℕ => cutRatio (graph (2*r))) atTop (𝓝 optimum) := by
  simpa only [div_one] using ratio_limit (V := fun r => Vertex (2*r))
    (fun r => graph (2*r)) (fun r => regular (2*r)) short_limit zero_lt_one classical_limit

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops
