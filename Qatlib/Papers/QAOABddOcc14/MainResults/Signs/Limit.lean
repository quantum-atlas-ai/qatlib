/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Sandwich
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.KernelLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The correct large-degree limit of Equations (51)–(53)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Signs

variable {n : ℕ}

open Readout Incidence
open Real (pi)
open scoped BigOperators

variable {T : Finset (Triple n)} {p q : Triple n}

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults.Message

/-- Degree-dependent contribution before multiplication by m/2. -/
def factor (D : ℕ) (g : ℝ) : ℝ :=
  Real.sin (g / Real.sqrt D) * Real.cos (g / Real.sqrt D) ^ (3*D)

/-- The cosine damping has exponent (3/2)g² in the limit. -/
theorem damping_limit (g : ℝ) :
    Tendsto (fun D : ℕ => Real.cos (g / Real.sqrt D) ^ (3*D)) atTop
      (𝓝 (Real.exp (-(3/2)*g^2))) := by
  have hc : Tendsto (fun D : ℕ => (Real.cos (g / Real.sqrt D) : ℂ)^D) atTop
      (𝓝 (Complex.exp (-(1/2:ℂ) * (g:ℂ)^2))) := by
    apply (Complex.tendsto_one_add_pow_exp_of_tendsto (cosine_difference g)).congr
    intro D
    simp
  have he : -(1/2:ℂ) * (g:ℂ)^2 = ((-(1/2)*g^2 : ℝ) : ℂ) := by push_cast;ring
  rw [he,← Complex.ofReal_exp] at hc
  have h : Tendsto (fun D : ℕ => Real.cos (g / Real.sqrt D)^D) atTop
      (𝓝 (Real.exp (-(1/2)*g^2))) := by
    simpa only [Function.comp_def,← Complex.ofReal_pow,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hc
  have hp := h.pow 3
  rw [← Real.exp_nat_mul,show ((3:ℕ):ℝ) * (-(1/2)*g^2) = -(3/2)*g^2 by norm_num;ring] at hp
  exact hp.congr fun D => by rw [← pow_mul,Nat.mul_comm]

/-- Equation (52) gives a limit after multiplication by √D. -/
theorem equation52 (g : ℝ) :
    Tendsto (fun D : ℕ => Real.sqrt D * factor D g) atTop (𝓝 (g * Real.exp (-(3/2)*g^2))) :=
  ((sine_kernel_limit g).mul (damping_limit g)).congr fun _ => by rw [factor,mul_assoc]

/-- At the optimizing value of g the limiting coefficient in (53) is
attained exactly. -/
theorem optimum :
    1 / Real.sqrt 3 * Real.exp (-(3/2)*(1 / Real.sqrt 3)^2) =
      1 / Real.sqrt (3 * Real.exp 1) := by
  rw [div_pow,Real.sq_sqrt (by norm_num),Real.sqrt_mul (by norm_num),
    ← Real.exp_half,show -(3/2:ℝ)*(1^2/3) = -(1/2) by norm_num,Real.exp_neg]
  field_simp

/-- Equation (53) is sharp in the degree limit. -/
theorem equation53 :
    Tendsto (fun D : ℕ => Real.sqrt D * factor D (1 / Real.sqrt 3)) atTop
      (𝓝 (1 / Real.sqrt (3 * Real.exp 1))) := by
  rw [← optimum]
  exact equation52 _

end Qatlib.Papers.QAOABddOcc14.MainResults.Signs
