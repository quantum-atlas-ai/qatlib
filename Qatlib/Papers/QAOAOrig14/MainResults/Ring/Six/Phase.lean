/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The algebraic angle of the two-layer solution

For u = exp(−2iθ), the reciprocal degree-six polynomial below
reduces to a cubic in cos(2θ). An exact root in the prescribed
angle range is enough. No floating-point angles are required.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six

open Real

/-- Real-time phase, with the sign of Eq. (2). -/
def phase (t : ℝ) : ℂ := Complex.exp (-Complex.I * (t:ℂ))

/-- Phase addition in the real parameter. -/
theorem phase_add (s t : ℝ) : phase s * phase t = phase (s+t) := by
  rw [phase,phase,phase,Complex.ofReal_add,mul_add,Complex.exp_add]

/-- Nonnegative integral powers multiply the phase parameter. -/
theorem phase_pow (t : ℝ) (m : ℕ) : phase t ^ m = phase (m*t) := by
  induction m with
  | zero => simp [phase]
  | succ m ih =>
    rw [pow_succ,ih,phase_add,Nat.cast_succ,add_mul,one_mul]

/-- Adding an integral turn has no effect on a phase. -/
theorem phase_turn (s t : ℝ) (k : ℤ) (h : s = t + k*(2*π)) : phase s = phase t := by
  have he : -Complex.I * (s:ℂ) = -Complex.I * (t:ℂ) +
      ((-k:ℤ) : ℂ) * (2 * (π:ℂ) * Complex.I) := by rw [h]; push_cast; ring
  rw [phase,phase,he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- The common factor of all unnormalized amplitudes with a
nonoptimal score on the six-site auxiliary ring. -/
def factor (u : ℂ) : ℂ := 3*u^6 - 6*u^5 - 3*u^4 - 4*u^3 - 3*u^2 - 6*u + 3

/-- Cubic equation selecting the real angle. -/
def cubic (t : ℝ) : ℝ := 3*t^3 - 3*t^2 - 3*t + 1

private theorem unit_relation (t : ℝ) :
    phase t ^ 2 - 2*(cos t : ℂ)*phase t + 1 = 0 := by
  have hs : phase t + phase (-t) = 2*(cos t : ℂ) := by
    rw [phase,phase,show -Complex.I * (t:ℂ) = ↑(-t) * Complex.I by push_cast; ring,
      show -Complex.I * (↑(-t):ℂ) = ↑t * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,cos_neg,sin_neg,Complex.ofReal_neg]
    ring
  have hp : phase t * phase (-t) = 1 := by rw [phase_add,add_neg_cancel]; simp [phase]
  rw [← hs]
  linear_combination -hp

/-- The real cubic condition implies the required cancellation
identity on the unit circle. -/
theorem factor_eq_zero {θ : ℝ} (h : cubic (cos (2*θ)) = 0) :
    factor (phase (2*θ)) = 0 := by
  let u := phase (2*θ)
  let t : ℂ := cos (2*θ)
  have h₁ : u^2 - 2*t*u + 1 = 0 := unit_relation _
  have h₂ : 3*t^3 - 3*t^2 - 3*t + 1 = 0 := by
    unfold cubic at h
    unfold t
    exact_mod_cast h
  change factor u = 0
  unfold factor
  linear_combination (3*u^4 + (6*t-6)*u^3 + (12*t^2-12*t-6)*u^2 + (6*t-6)*u + 3) * h₁ +
    8*u^3 * h₂

/-- Existence obtained from opposite endpoint signs, in the same
interval used to establish feasibility of the two angle vectors. -/
theorem angle_exists : ∃ θ ∈ Set.Icc (π/4) (π/2), cubic (cos (2*θ)) = 0 := by
  have h : Continuous (fun t : ℝ => cubic (cos (2*t))) := by unfold cubic; fun_prop
  apply intermediate_value_Icc' (by linarith only [pi_pos] : π/4 ≤ π/2) h.continuousOn
  rw [Set.mem_Icc]
  norm_num [show 2*(π/4) = π/2 by ring,show 2*(π/2) = π by ring,cubic]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six
