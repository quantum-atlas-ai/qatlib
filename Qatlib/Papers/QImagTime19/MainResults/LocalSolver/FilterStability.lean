/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.ReadoutError
import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.ConjugationCommutatorExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Error propagation through normalized imaginary-time filters

When local measurements are performed on the actual updated state,
its distance to the ideal trajectory matters. The bound for the
normalized filter of Eq. (28) of arXiv:1901.07653v3 retains the
dependence on the step size. The factor approaches one as the discretization is refined.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter

open Qatlib.Concepts.TrotterFormula.GeneralOrder

variable {ι : Type} [Fintype ι]

private theorem rescale (x : State ι) (hx : x ≠ 0) :
    (‖x‖:ℂ) • normalize x = x := by
  rw [normalize, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)), one_smul]

private theorem normalized_difference {x y : State ι} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x‖ * ‖y‖ * ‖normalize x - normalize y‖^2 + (‖x‖ - ‖y‖)^2 = ‖x-y‖^2 := by
  have he : (inner ℂ x y).re =
      ‖x‖ * ‖y‖ * (inner ℂ (normalize x) (normalize y)).re := by
    have h := congrArg Complex.re (congrArg₂ (inner ℂ) (rescale x hx) (rescale y hy))
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im] at h
    linarith
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_normalize_eq_one hx,
    norm_normalize_eq_one hy, show RCLike.re (K := ℂ) = Complex.re from rfl, he]
  ring

variable [DecidableEq ι] {τ : ℝ}
    {H : Matrix ι ι ℂ} {ψ φ : State ι}

private theorem norm_upper (hH : ‖H‖ ≤ 1) (τ : ℝ) (x : State ι) :
    ‖act (filterOp H τ) x‖ ≤ Real.exp |τ| * ‖x‖ := by
  have hb : ‖filterOp H τ‖ ≤ Real.exp |τ| := by
    refine (pf_matrix_exp_norm_le H (-τ)).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) hH
  exact (Matrix.l2_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

private theorem norm_lower (hH : ‖H‖ ≤ 1) (τ : ℝ) (hψ : ‖ψ‖ = 1) :
    1 ≤ Real.exp |τ| * ‖act (filterOp H τ) ψ‖ := by
  have h := norm_upper hH (-τ) (act (filterOp H τ) ψ)
  rwa [← act_mul, invert, act_one, hψ, abs_neg] at h

/-- The normalized exponential map on unit vectors has Lipschitz
factor at most `exp(2 |τ|)` at term norm at most one. -/
theorem filter_stability (hH : ‖H‖ ≤ 1) (τ : ℝ) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    ‖imaginaryStep H τ ψ - imaginaryStep H τ φ‖ ≤ Real.exp (2 * |τ|) * ‖ψ - φ‖ := by
  let x := act (filterOp H τ) ψ
  let y := act (filterOp H τ) φ
  have hx : x ≠ 0 := by
    intro h
    have h' := norm_lower hH τ hψ
    rw [show act (filterOp H τ) ψ = 0 from h, norm_zero, mul_zero] at h'
    exact not_le_of_gt zero_lt_one h'
  have hy : y ≠ 0 := by
    intro h
    have h' := norm_lower hH τ hφ
    rw [show act (filterOp H τ) φ = 0 from h, norm_zero, mul_zero] at h'
    exact not_le_of_gt zero_lt_one h'
  have hlow : 1 ≤ Real.exp |τ| ^ 2 * (‖x‖*‖y‖) := by
    have h := mul_le_mul (norm_lower hH τ hψ) (norm_lower hH τ hφ) zero_le_one (by positivity)
    rw [one_mul, mul_mul_mul_comm, ← sq] at h
    exact h
  have hup : ‖x-y‖ ≤ Real.exp |τ| * ‖ψ-φ‖ := by
    unfold x y
    rw [← act_sub]
    exact norm_upper hH _ _
  change ‖normalize x - normalize y‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (Real.exp |τ| ^ 2 * (‖x‖*‖y‖)) * ‖normalize x - normalize y‖^2 :=
      le_mul_of_one_le_left (sq_nonneg _) hlow
    _ ≤ Real.exp |τ| ^ 2 * ‖x-y‖^2 := by
      rw [mul_assoc, ← normalized_difference hx hy]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    _ ≤ Real.exp |τ| ^ 2 * (Real.exp |τ| * ‖ψ-φ‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hup 2) (sq_nonneg _)
    _ = _ := by rw [two_mul, Real.exp_add]; ring

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
