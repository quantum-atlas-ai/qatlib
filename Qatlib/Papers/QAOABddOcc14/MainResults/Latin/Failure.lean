/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Joint.Tails
public import Qatlib.Papers.QAOABddOcc14.MainResults.Latin.Counterexample
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The fixed-D probability claim fails even with sublinear additive slack
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Latin

open Incidence

variable {r D : ℕ}

open Joint Filter Topology

/-- The equation count tends to infinity at every fixed degree. -/
theorem grow (D : ℕ) :
    Tendsto (fun r : ℕ => ((system r D).card : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun r : ℕ => (r:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro r
  rw [count]
  exact_mod_cast Nat.le_mul_of_pos_right r (by positivity : 0 < (D+1)^2)

/-- An O(1/m) bound on the joint probability of any fraction above
the actual profile by a fixed positive margin. -/
theorem tail (hr : 0 < r) (D : ℕ) (γ : ℝ) {δ b : ℝ} (hδ : 0 < δ)
    (hb : (system r D).card * (profile D γ + δ) ≤ b) :
    success (system r D) γ b ≤ (spread D / δ^2) / (system r D).card := by
  have hm : (0:ℝ) < (system r D).card := by rw [count];positivity
  have he : (law (system r D) γ).expect (score (system r D)) =
      (system r D).card * profile D γ := by rw [mean,mean_eq]
  refine (upper _ _ (is_regular r D).bounded (mul_pos hm hδ) ?_).trans_eq ?_
  · rw [he,← mul_add]; exact hb
  · field_simp

/-- At every fixed D>0 and fixed phase, the asserted target of (54),
even decreased by o(m), has probability tending to zero on this family.
The probability covers the instance signs and the quantum output. -/
theorem probability_zero (hD : 0 < D) (γ : ℝ) (a : ℕ → ℝ)
    (ha : Tendsto (fun r => a r / (system r D).card) atTop (𝓝 0)) :
    Tendsto (fun r => success (system r D) γ
      ((system r D).card * target D - a r)) atTop (𝓝 0) := by
  let δ := (target D - profile D γ)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr (profile_lt hD γ))
  have hu : Tendsto (fun r => (spread D / δ^2) / (system r D).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (grow D)
  refine squeeze_zero' (Eventually.of_forall fun _ => success_nonneg _ _ _) ?_ hu
  filter_upwards [eventually_gt_atTop 0,ha.eventually (gt_mem_nhds hδ)] with r hr ha'
  have hm : (0:ℝ) < (system r D).card := by rw [count];positivity
  apply tail hr D γ hδ
  have h := (div_lt_iff₀ hm).mp ha'
  dsimp [δ] at h ⊢
  linarith only [h]

/-- In particular, the order-√m subtraction discussed after (57)
cannot fix a constant finite-degree bias. -/
theorem sqrt_slack (hD : 0 < D) (γ K : ℝ) :
    Tendsto (fun r => success (system r D) γ
      ((system r D).card * target D - K * Real.sqrt (system r D).card)) atTop (𝓝 0) := by
  apply probability_zero hD γ (fun r => K * Real.sqrt (system r D).card)
  have ht : Tendsto (fun r => K / Real.sqrt (system r D).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (grow D))
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hm : (0:ℝ) < (system r D).card := by rw [count];positivity
  field_simp
  rw [Real.sq_sqrt hm.le]

end Qatlib.Papers.QAOABddOcc14.MainResults.Latin
