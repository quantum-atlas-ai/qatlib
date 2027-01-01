/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Primitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact instanton action as a difference of primitives
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

variable {θ φ α : ℝ}

/-- The angular wells give ordered interior weight fractions. -/
theorem locations (h : Wells q s θ φ) :
    weight θ ∈ Set.Ioo (0:ℝ) 1 ∧ weight φ ∈ Set.Ioo (0:ℝ) 1 ∧ weight θ < weight φ :=
  ⟨inner h.1 h.2.2.2.1.scaled,inner h.1 h.2.2.2.2.scaled,
    weight_strict h.2.2.2.1.1 h.2.2.2.2.1 (h.2.1.trans h.2.2.1)⟩

private theorem between (h : Wells q s θ φ) (ha : α ∈ Set.Icc θ φ) :
    α ∈ Set.Icc (0:ℝ) π ∧ weight α ∈ Set.Ioo (0:ℝ) 1 := by
  have hθ := h.2.2.2.1
  have hφ := h.2.2.2.2
  have he : α ∈ Set.Icc (0:ℝ) π := ⟨hθ.1.1.trans ha.1,ha.2.trans hφ.1.2⟩
  have hh := locations h
  exact ⟨he,hh.1.1.trans_le (weight_strict.monotoneOn hθ.1 he ha.1),
    (weight_strict.monotoneOn he hφ.1 ha.2).trans_lt hh.2.1.2⟩

/-- The momentum has exactly the angular normalization in Eq. (26b). -/
theorem phase_eq (h : Wells q s θ φ) (ha : α ∈ Set.Icc θ φ) :
    momentum q s (weight α) = instantonPhase q s θ α := by
  have hθ := h.2.2.2.1
  have hs : 2*√(weight α*(1-weight α)) = sin α := by
    rw [← show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)],
      ← sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show 4*(weight α*(1-weight α)) = (sin α)^2 by
        unfold weight
        linarith only [sin_sq_add_cos_sq α],sqrt_sq (h.sin_pos ha).le]
  rw [momentum,instantonPhase,weight_eq q s (between h ha).1,weight_eq q s hθ.1,
    hθ.scaled.value,bond,show 2*(2*(1-s)*√(weight α*(1-weight α))) =
      2*(1-s)*sin α by rw [← hs]; ring]

/-- The change of variables cancels the one-half and the sine in Eq. (26a). -/
theorem action_eq (h : Wells q s θ φ) :
    instantonAction q s θ φ = primitive q s (weight φ)-primitive q s (weight θ) := by
  let f := fun α => (1/2:ℝ)*(instantonPhase q s θ α*sin α)
  have hc : ContinuousOn f (Set.uIcc θ φ) := by
    rw [Set.uIcc_of_le (h.2.1.trans h.2.2.1).le]
    exact continuousOn_const.mul h.continuous
  rw [instantonAction,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := primitive q s ∘ weight) ?_ hc.intervalIntegrable
  intro α hα
  rw [Set.uIcc_of_le (h.2.1.trans h.2.2.1).le] at hα
  have hw : HasDerivAt weight (sin α/2) α := by
    unfold weight
    simpa using ((hasDerivAt_cos α).const_sub 1).div_const 2
  have hd := (primitive_deriv q h.1.2 (between h hα).2).comp α hw
  rw [phase_eq h hα] at hd
  convert hd using 1
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
