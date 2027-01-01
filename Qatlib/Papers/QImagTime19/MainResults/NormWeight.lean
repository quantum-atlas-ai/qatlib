/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.MettsColumns
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.GeneralTrotterOrderConsumers

/-!
# Normalization in the first-order QITE update

Equation (3) of arXiv:1901.07653v3 concerns the squared norm before
normalization. The bound below applies to every finite Hermitian
Hamiltonian and does not require a product input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.NormWeight

open Matrix FilterScale Asymptotics Topology
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.GeneralOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Explicit quadratic exponential tail in Euclidean operator norm. -/
theorem exponential_tail (A : Matrix ι ι ℂ) (t : ℝ) :
    ‖NormedSpace.exp (t • A) - (1 + t • A)‖ ≤
      Real.exp (|t| * ‖A‖) * (|t| * ‖A‖)^2 / 2 := by
  have h := general_trotter_taylor_tail [A] t 2
  norm_num [suzukiMass, suzukiExponentialWord, Finset.sum_range_succ, Nat.factorial] at h
  exact h

/-- Linearizing the unnormalized vector incurs at most the same operator
error for normalized inputs. -/
theorem first_order (A : Matrix ι ι ℂ) (t : ℝ) {ψ : State ι} (hψ : ‖ψ‖ = 1) :
    ‖act (filterOp A t) ψ - (ψ - (t : ℂ) • act A ψ)‖ ≤
      Real.exp (|t| * ‖A‖) * (|t| * ‖A‖)^2 / 2 := by
  have h := exponential_tail A (-t)
  rw [abs_neg] at h
  have h₁ : ‖act (filterOp A t - (1 + (-t) • A)) ψ‖ ≤
      ‖filterOp A t - (1 + (-t) • A)‖ * ‖ψ‖ := Matrix.l2_opNorm_mulVec _ _
  rw [hψ, mul_one] at h₁
  convert h₁.trans h using 2
  ext i
  simp only [act, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec]
  simp [Complex.real_smul, sub_eq_add_neg]

variable {H : Matrix ι ι ℂ} {ψ : State ι}

/-- The squared norm is exactly the expectation of the double-time filter. -/
theorem identity (hH : H.IsHermitian) (τ : ℝ) (ψ : State ι) :
    (weight H τ ψ : ℂ) = inner ℂ ψ (act (filterOp H (2*τ)) ψ) := by
  rw [← FilterIdentity.weight_eq, effect, (QLanczosBound.Trajectory.hermitian hH _).eq,
    ← QLanczosBound.Trajectory.filter_add, two_mul]

/-- A uniform finite-step error bound, without neglecting the normalization. -/
theorem residual (hH : H.IsHermitian) (hψ : ‖ψ‖ = 1) (τ : ℝ) :
    |weight H τ ψ - (1 - 2 * τ * (inner ℂ ψ (act H ψ)).re)| ≤
      Real.exp (|2*τ| * ‖H‖) * (|2*τ| * ‖H‖)^2 / 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) ψ
    (act (filterOp H (2*τ)) ψ - (ψ - ((2*τ : ℝ) : ℂ) • act H ψ))
  rw [hψ, one_mul] at h
  have he := (Complex.abs_re_le_norm _).trans (h.trans (first_order H (2*τ) hψ))
  rw [inner_sub_right, inner_sub_right, inner_smul_right, ← identity hH,
    inner_self_eq_norm_sq_to_K, hψ] at he
  simpa [Complex.mul_re] using he

/-- Eq. (3) in its small-step form, for either sign of the time step. -/
theorem equation_three (hH : H.IsHermitian) (hψ : ‖ψ‖ = 1) :
    (fun τ : ℝ => weight H τ ψ - (1 - 2*τ*(inner ℂ ψ (act H ψ)).re)) =O[𝓝 0]
      (fun τ : ℝ => τ^2) := by
  refine IsBigO.of_bound (2 * Real.exp (2 * ‖H‖) * ‖H‖^2) ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1)] with τ hτ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ)]
  refine (residual hH hψ τ).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht : 2 * |τ| * ‖H‖ ≤ 2 * ‖H‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht)
    (sq_nonneg (2 * |τ| * ‖H‖))
  refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [mul_pow, mul_pow, sq_abs]
  ring

end Qatlib.Papers.QImagTime19.MainResults.NormWeight
