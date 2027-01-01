/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Phases.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Nonsingular conversion between the two last-step phase equations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Phases

open scoped Classical
open Real (sqrt pi)

open Real (sin cos)

variable {θ α φ ϕ : ℝ} {m : ℕ}

theorem half_products (x : ℝ) :
    1 + phase (2*x) = phase x * (2*(cos x:ℂ)) ∧
    1 - phase (2*x) = phase x * (-2*Complex.I*(sin x:ℂ)) := by
  have hi : 1 = phase x * phase (-x) := by
    rw [phase,phase,Complex.ofReal_neg,neg_mul,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  have hsq : phase (2*x) = phase x * phase x := by
    rw [two_mul,phase,Complex.ofReal_add,add_mul,Complex.exp_add,phase]
  rw [hi,hsq,← mul_add,← mul_sub]
  have hc : phase x = (cos x:ℂ) + (sin x:ℂ)*Complex.I := by
    rw [phase,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  have hn : phase (-x) = (cos x:ℂ) - (sin x:ℂ)*Complex.I := by
    rw [phase,Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,
      Complex.sin_neg,Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  rw [hn,hc]
  constructor <;> ring

theorem half_rule (hp : 0 < φ) (hu : φ < 2*pi) :
    (1-phase φ) * (Complex.I * (coord φ:ℂ)) = 1+phase φ := by
  have hs : sin (φ/2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
    (by linarith only [hp]) (by linarith only [hu])).ne'
  have hh := half_products (φ/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  rw [hh.1,hh.2,coord,Complex.ofReal_div]
  calc
    _ = phase (φ/2) * (-2 * Complex.I^2 * (cos (φ/2):ℂ)) := by
      have hsc : (sin (φ/2):ℂ) ≠ 0 := by exact_mod_cast hs
      field_simp
    _ = _ := by rw [Complex.I_sq]; ring

theorem phase_ne_one (hp : 0 < φ) (hu : φ < 2*pi) : 1 - phase φ ≠ 0 := by
  intro h
  have he := half_rule hp hu
  rw [h,zero_mul,← sub_eq_zero.mp h] at he
  norm_num at he

theorem factor (hp : 0 < φ) (hu : φ < 2*pi) (θ : ℝ) :
    (1-phase φ)*denominator θ φ =
      2*((1-phase φ)*(sin θ:ℂ)^2 + phase φ) := by
  rw [denominator,mul_add,half_rule hp hu,Real.cos_two_mul_eq_one_sub]
  push_cast
  ring

/-- Equation (11), with sin θ = √a and cos θ = √(1-a). -/
def cancel (θ α φ ϕ : ℝ) : Prop :=
  phase ϕ * (1-phase φ) * (sin θ:ℂ) * (sin α:ℂ) =
    ((1-phase φ)*(sin θ:ℂ)^2 + phase φ) * ((cos α:ℂ) / (cos θ:ℂ))

theorem equation (hp : 0 < φ) (hu : φ < 2*pi)
    (hd : denominator θ φ ≠ 0) (hc : cos θ ≠ 0) (hs : sin α ≠ 0) (ϕ : ℝ) :
    cancel θ α φ ϕ ↔ rhs θ φ ϕ = ((cos α / sin α:ℝ):ℂ) := by
  have htt : (cos θ:ℂ) ≠ 0 := by exact_mod_cast hc
  have haa : (sin α:ℂ) ≠ 0 := by exact_mod_cast hs
  rw [cancel,← mul_div_assoc,eq_div_iff htt,rhs,Complex.ofReal_div,
    div_eq_div_iff hd haa]
  have ht : (sin (2*θ):ℂ) = 2*(sin θ:ℂ)*(cos θ:ℂ) := by
    rw [Real.sin_two_mul]
    push_cast
    rfl
  rw [ht]
  constructor
  · intro h
    apply (mul_right_inj' (phase_ne_one hp hu)).mp
    linear_combination 2*h - (cos α:ℂ)*(factor hp hu θ)
  · intro h
    linear_combination ((1-phase φ)*h + (cos α:ℂ)*(factor hp hu θ)) / 2

end Qatlib.Papers.AmpEstBrass00.MainResults.Phases
