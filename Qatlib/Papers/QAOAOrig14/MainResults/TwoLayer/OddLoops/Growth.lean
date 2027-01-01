/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Multiplicity
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Growth of the odd-cycle family

Take 2r+1 cells. Their linear number of vertices is negligible
compared with the number of selected induced odd cycles.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops

open Filter Topology

/-- The graph sizes diverge. -/
theorem order_growth : Tendsto (fun r : ℕ => Fintype.card (Vertex (2*r))) atTop atTop :=
  tendsto_atTop_mono (fun r => by rw [order]; change r ≤ _; omega) tendsto_id

/-- The number of distinct selected long odd cycles divided by
the number of vertices tends to infinity. -/
theorem many_per_vertex :
    Tendsto (fun r : ℕ => ((collection (2*r)).card : ℝ) / Fintype.card (Vertex (2*r)))
      atTop atTop := by
  have hu : Tendsto (fun r : ℕ => 2*r+1) atTop atTop :=
    tendsto_atTop_mono (fun r => by change r ≤ _; omega) tendsto_id
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).comp hu
  have he : Tendsto (fun r : ℕ =>
      (Fintype.card (Vertex (2*r)) : ℝ) / (collection (2*r)).card) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc := h.mul_const 30
      rw [zero_mul] at hc
      refine hc.congr' (Eventually.of_forall fun r => ?_)
      simp only [Function.comp_apply,pow_one,order,count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring
    · exact Eventually.of_forall fun r => by
        rw [Set.mem_Ioi,order,count]
        positivity
  refine he.inv_tendsto_nhdsGT_zero.congr' (Eventually.of_forall fun r => ?_)
  rw [Pi.inv_apply,inv_div]

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops
