/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap.Conditional
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# High probability on a typical choice of the right-hand sides
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap

variable {n : ℕ}

open Real (sqrt sin cos exp log)
open Joint (angle)

variable {d : ℕ}

open Joint Latin Incidence
open Filter Topology

/-- At full degree d+1 at most this fraction of sign assignments can
have conditional failure probability at least η. -/
theorem most (T : Finset (Triple n)) (hb : bounded T d) (hm : 0 < T.card)
    {η : ℝ} (hη : 0 < η) :
    exceptional T (angle (d+1)) (T.card * target (d+1)) η ≤
      ((spread d / (profile d (angle (d+1)) - target (d+1))^2) / T.card) / η := by
  refine (exceptional_le _ _ _ hη).trans (div_le_div_of_nonneg_right ?_ hη.le)
  linarith only [abstract_probability T hb hm]

/-- At the body's stronger threshold the fraction of instances for which
even an η chance of success remains goes to zero. This applies at every
fixed cost angle, including the one used in the paper. -/
theorem rare (hd : 0 < d) (γ : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun r => frequent (system r d) γ ((system r d).card * target d) η)
      atTop (𝓝 0) := by
  have h : Tendsto (fun r => success (system r d) γ ((system r d).card * target d) / η)
      atTop (𝓝 0) := by
    simpa only [zero_mul,sub_zero,zero_div] using (sqrt_slack hd γ 0).div_const η
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_
    (fun _ => frequent_le _ _ _ hη)
  intro r
  apply Finset.sum_nonneg
  intro ε _
  exact mul_nonneg (by unfold assignWeight; positivity) (ite_nonneg zero_le_one le_rfl)

end Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap
