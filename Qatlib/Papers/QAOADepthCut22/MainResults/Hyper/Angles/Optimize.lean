/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Frequency
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Eliminating one of the 2p real parameters in Eq. (5.2)

With all phases and the preceding mixers fixed, three objective
evaluations determine a globally optimal last mixer. The expression
also covers a constant landscape in this coordinate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Real

namespace Terminal

variable {p : ℕ} (β : Fin p → ℝ) (γ : Fin (p+1) → ℝ)

/-- Objective as a function of the last mixer. -/
def score (θ : ℝ) := (nuPInf (append β θ) γ).re

/-- Constant part from two opposite phases of the fourth harmonic. -/
def offset := (score β γ 0 + score β γ (π/4)) / 2

/-- Cosine and sine amplitudes, packed as a complex pair. -/
def vector : ℂ := ⟨(score β γ 0 - score β γ (π/4)) / 2,score β γ (π/8) - offset β γ⟩

/-- A maximizing choice, including when the vector vanishes. -/
def optimizer := (vector β γ).arg / 4

/-- The value obtained by optimizing over this entire coordinate. -/
def peak := offset β γ + ‖vector β γ‖

/-- Interpolation identity from the three evaluations at 0, π/4 and π/8. -/
theorem interpolate (θ : ℝ) :
    score β γ θ = offset β γ +
      Real.cos (4*θ) * (vector β γ).re + Real.sin (4*θ) * (vector β γ).im := by
  obtain ⟨x,y,z,h⟩ := cosine_sine β γ
  simp only [offset,vector,score,h,mul_zero,Real.cos_zero,Real.sin_zero,
    show 4*(π/4) = π by ring,show 4*(π/8) = π/2 by ring,
    Real.cos_pi,Real.sin_pi,Real.sin_pi_div_two,Real.cos_pi_div_two]
  ring

/-- Phase representation that stays valid for zero amplitude. -/
theorem phase_form (θ : ℝ) :
    score β γ θ = offset β γ +
      ‖vector β γ‖ * Real.cos (4*θ - (vector β γ).arg) := by
  rw [interpolate,Real.cos_sub,← Complex.norm_mul_cos_arg,← Complex.norm_mul_sin_arg]
  ring

/-- Bound for every real terminal angle. -/
theorem upper (θ : ℝ) : score β γ θ ≤ peak β γ := by
  rw [phase_form,peak]
  exact add_le_add_right (mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)) _

/-- The indicated angle attains the bound exactly. -/
theorem attained : score β γ (optimizer β γ) = peak β γ := by
  rw [phase_form,optimizer,show 4 * ((vector β γ).arg / 4) = (vector β γ).arg by ring,
    sub_self,Real.cos_zero,mul_one]
  rfl

/-- The exact maximum over the last mixer at any positive depth. -/
theorem greatest :
    IsGreatest (Set.range (fun θ => (nuPInf (append β θ) γ).re)) (peak β γ) := by
  refine ⟨⟨optimizer β γ,attained β γ⟩,?_⟩
  rintro _ ⟨θ,rfl⟩
  exact upper β γ θ

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
