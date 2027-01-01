/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.JointPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two coefficients of diffusion on a normalized miss

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

/-- The unnormalized projected vector has an exact two-component image. -/
theorem image (M : I → Bool) (h : Normalized ψ) :
    advance M ψ ψ = ((2 * mass M false ψ : ℝ) : ℂ) • keep M true ψ +
      (gain M ψ : ℂ) • keep M false ψ := by
  funext i
  rw [coordinates M h]
  cases hi : M i <;> simp [keep,hi]

/-- Reflection of the joint non-target direction, including zero target weight. -/
theorem turn (M : I → Bool) (h : Normalized ψ) (hd : 0 < mass M false ψ) :
    diffuse ψ *ᵥ direction M false ψ =
      ((2 * Real.sqrt (mass M false ψ) * Real.sqrt (mass M true ψ) : ℝ) : ℂ) •
        direction M true ψ + (gain M ψ : ℂ) • direction M false ψ := by
  have hr : (Real.sqrt (mass M false ψ))⁻¹ * (2 * mass M false ψ) =
      2 * Real.sqrt (mass M false ψ) := by
    rw [← div_eq_inv_mul,div_eq_iff (Real.sqrt_pos.2 hd).ne']
    nlinarith only [Real.sq_sqrt hd.le]
  conv_lhs => rw [direction,mulVec_smul]
  change _ • advance M ψ ψ = _
  rw [image M h,smul_add,smul_smul,← Complex.ofReal_mul,hr]
  conv_rhs => rw [Complex.ofReal_mul,mul_smul,restore]
  conv_rhs => rhs; rw [direction,smul_comm]

omit [DecidableEq I] in
/-- The trigonometric magnitude sin(2θ) as a positive square root. -/
theorem transverse (M : I → Bool) (h : Normalized ψ) :
    2 * Real.sqrt (mass (select M) false (joint (coin (1/2)) ψ)) *
      Real.sqrt (mass (select M) true (joint (coin (1/2)) ψ)) =
      Real.sqrt (1 - mass M false ψ^2) := by
  have he : 0 ≤ (1 - mass M false ψ)/2 := by
    rw [← half_joint M h]
    exact mass_nonneg _ _ _
  have hl := mass_nonneg M false ψ
  rw [initial_reject M h,half_joint M h]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt he,Real.sq_sqrt (by positivity)]
  have hp : 0 ≤ 1 - mass M false ψ ^ 2 := by nlinarith only [hl,he]
  rw [Real.sq_sqrt hp]
  ring

/-- Equation (5) with the phases determined by the preparation. -/
theorem equation_five (M : I → Bool) (h : Normalized ψ) :
    let φ := joint (coin (1/2)) ψ
    diffuse φ *ᵥ direction (select M) false φ =
      (Real.sqrt (1 - mass M false ψ^2) : ℂ) • direction (select M) true φ +
        (mass M false ψ : ℂ) • direction (select M) false φ := by
  dsimp only
  rw [turn _ (normalized half_coin.1 h) (reject_pos M h),transverse M h,half_gain M h]

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
