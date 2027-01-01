/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Dimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Bounding the distance to an exact optimizing angle

Translate by a period to the closest representative. Jordan's
inequality then bounds the squared angular error by the objective loss
divided by the harmonic amplitude.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Real

namespace Terminal

variable {p : ℕ} (β : Fin p → ℝ) (γ : Fin (p+1) → ℝ)

/-- An observable lower bound for the amplitude of the fourth harmonic. -/
theorem amplitude : peak β γ - score β γ 0 ≤ 2 * ‖vector β γ‖ := by
  rw [peak,interpolate]
  simp only [mul_zero,Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero]
  linarith only [(abs_le.mp (Complex.abs_re_le_norm (vector β γ))).1]

private theorem chord {x : ℝ} (hx : |x| ≤ π) : x^2 ≤ 5 * (1 - Real.cos x) := by
  have hh : (1:ℝ)/5 ≤ 2 / π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [Real.pi_pos,Real.pi_lt_d2]
  have hs := mul_le_mul_of_nonneg_right hh (sq_nonneg x)
  linarith only [hs,Real.cos_le_one_sub_mul_cos_sq hx]

/-- An optimizer within the indicated error. No unique representative
or nonzero amplitude is required. -/
theorem nearby (θ : ℝ) :
    ∃ ψ : ℝ, score β γ ψ = peak β γ ∧
      16 * ‖vector β γ‖ * (θ-ψ)^2 ≤ 5 * (peak β γ - score β γ θ) := by
  let a := (vector β γ).arg
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos (4*θ-a) (-π)
  let x := 4*θ-a + n • (2*π)
  have hx : |x| ≤ π :=
    abs_le.mpr ⟨hn.1.le,hn.2.trans (by linarith)⟩
  let ψ := θ-x/4
  have he : 4*ψ-a = -(n • (2*π)) := by unfold ψ x;ring
  refine ⟨ψ,?_,?_⟩
  · rw [phase_form,peak,he,Real.cos_neg,zsmul_eq_mul,Real.cos_int_mul_two_pi,mul_one]
  · have hp : Real.cos x = Real.cos (4*θ - (vector β γ).arg) := by
      rw [show x = 4*θ-a + n • (2*π) from rfl,zsmul_eq_mul,Real.cos_add_int_mul_two_pi]
    rw [peak,phase_form,← hp,show θ-ψ = x/4 by unfold ψ;ring]
    linarith only [mul_le_mul_of_nonneg_left (chord hx) (norm_nonneg (vector β γ))]

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
