/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Phases.Angles
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An angle for a given unit scalar and an inverse cotangent for a real number
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Phases

open scoped Classical
open Real (sqrt pi)

open Real (sin cos)

variable {θ α φ ϕ : ℝ} {m : ℕ}

def phase (α : ℝ) := Complex.exp ((α:ℂ) * Complex.I)

theorem phase_norm (α : ℝ) : ‖phase α‖ = 1 := by
  simp [phase,Complex.norm_exp]

theorem phase_choice (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 2*pi ∧ phase α = z := by
  have ha : phase z.arg = z := by
    simpa [phase,hz] using Complex.norm_mul_exp_arg_mul_I z
  rcases le_or_gt 0 z.arg with hp|hn
  · exact ⟨z.arg,hp,by linarith only [Complex.arg_le_pi z,Real.pi_pos],ha⟩
  · refine ⟨z.arg + 2*pi,by linarith only [Complex.neg_pi_lt_arg z,Real.pi_pos],
      by linarith only [hn],?_⟩
    unfold phase at ha ⊢
    rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,add_mul,Complex.exp_add,
      Complex.exp_two_pi_mul_I,mul_one,ha]

/-- The real cotangent coordinate that appears in Equation (12). -/
def coord (φ : ℝ) := cos (φ/2) / sin (φ/2)

theorem coord_choice (u : ℝ) :
    ∃ φ : ℝ, 0 < φ ∧ φ < 2*pi ∧ coord φ = u := by
  refine ⟨2 * (pi/2 - Real.arctan u),by linarith only [Real.arctan_lt_pi_div_two u],
    by linarith only [Real.neg_pi_div_two_lt_arctan u],?_⟩
  rw [coord,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub,← Real.tan_eq_sin_div_cos,Real.tan_arctan]

/-- The complex denominator in Equation (12). -/
def denominator (θ φ : ℝ) : ℂ :=
  -(cos (2*θ):ℂ) + Complex.I * (coord φ:ℂ)

theorem denominator_sq (θ φ : ℝ) :
    ‖denominator θ φ‖^2 = cos (2*θ)^2 + coord φ ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold denominator
  generalize cos (2*θ) = x
  simp
  ring

end Qatlib.Papers.AmpEstBrass00.MainResults.Phases
