/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Sandwich
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The asymptotic coefficient in (53) is strictly too large at finite degree
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Signs

variable {n : ℕ}

open Readout Incidence
open Real (pi)
open scoped BigOperators

variable {T : Finset (Triple n)} {p q : Triple n}

/-- The elementary exponential envelope is strict away from sine zero.
This remains strict at a vanishing cosine. -/
theorem finite_product (k : ℕ) (hk : 0 < k) (γ : ℝ) :
    (k:ℝ) * (Real.sin γ)^2 * ((Real.cos γ)^2)^k < Real.exp (-1) := by
  let t := (Real.sin γ)^2
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rcases (sq_nonneg (Real.sin γ)).eq_or_lt with hs|hs
  · rw [← hs,mul_zero,zero_mul]
    exact Real.exp_pos _
  have hc : (Real.cos γ)^2 < Real.exp (-t) := by
    have he := Real.sin_sq_add_cos_sq γ
    rw [show (Real.cos γ)^2 = -t + 1 by unfold t;linarith]
    exact Real.add_one_lt_exp (neg_ne_zero.mpr hs.ne')
  have he : (k:ℝ) * t ≤ Real.exp (k*t-1) := by
    linarith only [Real.add_one_le_exp ((k:ℝ)*t-1)]
  calc
    _ < (k:ℝ)*t * Real.exp (-t)^k :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hc (sq_nonneg _) hk.ne') (mul_pos hk' hs)
    _ ≤ Real.exp (k*t-1) * Real.exp (-t)^k :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;ring

/-- For any positive k, no real angle attains 1/√(ek) in the finite
trigonometric profile. The estimate is valid for both signs. -/
theorem finite_factor (k : ℕ) (hk : 0 < k) (γ : ℝ) :
    |Real.sin γ * Real.cos γ ^ k| < 1 / Real.sqrt (k * Real.exp 1) := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have hp := finite_product k hk γ
  rw [Real.exp_neg,← one_div,lt_div_iff₀ (Real.exp_pos _)] at hp
  have hsq : (|Real.sin γ * Real.cos γ ^ k| * Real.sqrt (k * Real.exp 1)) ^ 2 < 1 := by
    rw [mul_pow,sq_abs,Real.sq_sqrt (by positivity),mul_pow,pow_right_comm (Real.cos γ)]
    nlinarith only [hp]
  rw [lt_div_iff₀ (by positivity)]
  nlinarith only [hsq]

end Qatlib.Papers.QAOABddOcc14.MainResults.Signs
