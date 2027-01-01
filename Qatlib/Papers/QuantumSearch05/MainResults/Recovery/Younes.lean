/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.UniformFailure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Single-query comparison under the uniform prior in Section 5

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open scoped Interval

/-- The lower endpoint of the fraction interval is not the minimum of the success curve. -/
theorem left_value : younesSuccess (3/4) = 15/16 ∧ younesSuccess (3/4) ≠ 25/27 := by
  norm_num [younesSuccess]

/-- The lower bound in the single-query interval is attained only at 5/6. -/
theorem unique_minimum {f : ℝ} (hf : 3/4 ≤ f) :
    younesSuccess f = 25/27 ↔ f=5/6 := by
  have he : 27*younesSuccess f-25 = (3*f-1)*(6*f-5)^2 := by
    unfold younesSuccess
    ring
  constructor
  · intro h
    have hx : (3*f-1)*(6*f-5)^2 = 0 := by linarith only [he,h]
    have ht := (mul_eq_zero.mp hx).resolve_left (by linarith only [hf])
    exact (show f=5/6 by linarith only [sq_eq_zero_iff.mp ht])
  rintro rfl
  norm_num [younesSuccess]

/-- The printed lower limit of 0.94 fails at an interior point. -/
theorem below_printed :
    (3/4:ℝ) < 5/6 ∧ (5/6:ℝ) < 1 ∧ younesSuccess (5/6) < 94/100 := by
  norm_num [younesSuccess]

/-- A primitive of the failure law, including its linear term. -/
def primitive (x : ℝ) := x-5/2*x^2+8/3*x^3-x^4

/-- Differentiation recovers the pointwise single-query failure probability. -/
theorem primitive_derivative (x : ℝ) : HasDerivAt primitive (younesFailure x) x := by
  have h := hasDerivAt_id' x
  convert ((h.sub ((h.pow 2).const_mul (5/2))).add
    ((h.pow 3).const_mul (8/3))).sub (h.pow 4) using 1
  · rfl
  unfold younesFailure younesSuccess
  ring

/-- Integrate the Younes failure law against the stated uniform density. -/
theorem younes_uniform_mean :
    (4:ℝ)*(∫ f in (3/4:ℝ)..1, younesFailure f) = 11/192 := by
  have hc : Continuous younesFailure := by unfold younesFailure younesSuccess; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => primitive_derivative x) (hc.intervalIntegrable _ _)]
  norm_num [primitive]

/-- The two exact mean ratios differ from the factor at the boundary. -/
theorem uniform_comparison :
    (∫ f in (3/4:ℝ)..1, phaseShiftFailure f) =
      (3/16)*(∫ f in (3/4:ℝ)..1, classicalTwoPickFailure f) ∧
    (∫ f in (3/4:ℝ)..1, phaseShiftFailure f) =
      (3/44)*(∫ f in (3/4:ℝ)..1, younesFailure f) := by
  constructor
  · linarith only [classical_two_pick_uniform_mean,phase_shift_uniform_mean]
  · linarith only [younes_uniform_mean,phase_shift_uniform_mean]

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
