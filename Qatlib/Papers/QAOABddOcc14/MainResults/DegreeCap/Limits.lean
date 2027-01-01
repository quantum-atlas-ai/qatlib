/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap.Abstract
public import Qatlib.Papers.QAOABddOcc14.MainResults.Latin.Failure
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Opposite limits on the same random instances and the same executed circuit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap

variable {n : ℕ}

open Real (sqrt sin cos exp log)
open Joint (angle)

variable {d : ℕ}

open Filter Topology Latin Joint

private theorem at_most_one (T : Finset (Triple n)) (γ b : ℝ) :
    success T γ b ≤ 1 := by
  refine le_trans ?_ (law T γ).sum_one.le
  refine Finset.sum_le_sum fun z _ => mul_le_of_le_one_right ((law T γ).nonneg _) ?_
  dsimp only
  split <;> simp

/-- At the abstract's numeric threshold a single measurement succeeds
with probability tending to one as the regular systems grow. -/
theorem full_degree (d : ℕ) :
    Tendsto (fun r => success (system r d) (angle (d+1))
      ((system r d).card * target (d+1))) atTop (𝓝 1) := by
  let K := spread d / (profile d (angle (d+1)) - target (d+1))^2
  have ht : Tendsto (fun r : ℕ => K / (system r d).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (grow d)
  have h : Tendsto (fun r : ℕ => 1 - K / (system r d).card) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => at_most_one _ _ _)
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact abstract_probability _ (is_regular r d).bounded (by rw [count]; positivity)

/-- Even keeping the preparation fixed, substituting the excess degree
for the full degree changes limiting success from one to zero. -/
theorem two_limits (hd : 0 < d) :
    Tendsto (fun r => success (system r d) (angle (d+1))
      ((system r d).card * target (d+1))) atTop (𝓝 1) ∧
    Tendsto (fun r => success (system r d) (angle (d+1))
      ((system r d).card * target d)) atTop (𝓝 0) := by
  refine ⟨full_degree d,?_⟩
  simpa only [zero_mul,sub_zero] using sqrt_slack hd (angle (d+1)) 0

end Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap
