/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed pair of angles for cubic MaxCut

The edge function is indexed by the number of common neighbors.
At these angles the loss from the triangle-free value is linear in
that number. All constants here are exact.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open Real

/-- Depth-one edge value for the cubic case. The inputs 2, 1 and 0
correspond respectively to the three terms of Eq. (32). -/
def edgeValue (γ β : ℝ) (c : ℕ) : ℝ :=
  1/2 + sin (4*β) * sin γ * cos γ ^ 2 / 2 -
    sin (2*β) ^ 2 * cos γ ^ (4 - 2*c) * (1 - cos (2*γ) ^ c) / 4

/-- A cost angle attaining the optimum on the six-site tree. -/
def costAngle : ℝ := arcsin (√3 / 3)

/-- The corresponding mixer angle. -/
def mixerAngle : ℝ := π / 8

/-- Exact value of the ratio reported as 0.6924 in Section V. -/
def guarantee : ℝ := 1/2 + √3 / 9

/-- The displayed four-digit lower bound is strict. The gap also
covers an additive loss of 1/20000 of a nonzero optimal cut. -/
theorem guarantee_bounds : 0.69245 < guarantee ∧ guarantee < 0.692451 := by
  have hlo : 1.73205 < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have hhi : √3 < 1.732059 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold guarantee
  constructor <;> linarith only [hlo,hhi]

/-- Both angles lie in the prescribed boxes of Eqs. (2) and (4). -/
theorem angles_allowed :
    costAngle ∈ Set.Icc 0 (2*π) ∧ mixerAngle ∈ Set.Icc 0 π := by
  refine ⟨⟨arcsin_nonneg.mpr (div_nonneg (sqrt_nonneg _) (by norm_num)),?_⟩,?_,?_⟩
  · exact (arcsin_le_pi_div_two _).trans (by linarith only [pi_pos])
  · exact div_nonneg pi_pos.le (by norm_num)
  · unfold mixerAngle
    linarith only [pi_pos]

/-- Trigonometric data used for all three local evaluations. -/
theorem angle_values :
    sin costAngle = √3 / 3 ∧ cos costAngle ^ 2 = 2/3 ∧
      cos (2*costAngle) = 1/3 ∧ sin (4*mixerAngle) = 1 ∧
      sin (2*mixerAngle) ^ 2 = 1/2 := by
  have hs : sin costAngle = √3 / 3 := by
    apply sin_arcsin
    · linarith only [sqrt_nonneg 3]
    · have h : √3 < 3 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
      linarith only [h]
  have hc : cos costAngle ^ 2 = 2/3 := by
    rw [cos_sq',hs,div_pow,sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hs,hc,?_,?_,?_⟩
  · rw [cos_two_mul,hc]
    norm_num
  · rw [show 4*mixerAngle = π/2 by unfold mixerAngle; ring, sin_pi_div_two]
  · rw [show 2*mixerAngle = π/4 by unfold mixerAngle; ring, sin_pi_div_four,
      div_pow,sq_sqrt (by norm_num)]
    norm_num

/-- Exact values of the g6, g5 and g4 edges in that order. -/
theorem fixed_values :
    edgeValue costAngle mixerAngle 0 = guarantee ∧
    edgeValue costAngle mixerAngle 1 = guarantee - 1/18 ∧
    edgeValue costAngle mixerAngle 2 = guarantee - 1/9 := by
  obtain ⟨hs,hc,h₂,h₄,hb⟩ := angle_values
  unfold edgeValue guarantee
  norm_num [hs,hc,h₂,h₄,hb]
  all_goals ring

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
