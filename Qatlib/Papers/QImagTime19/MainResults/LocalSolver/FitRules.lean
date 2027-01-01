/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PauliFit
import Qatlib.Papers.QImagTime19.MainResults.NormWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite displacement and the first-order QITE prediction

The finite target in Eq. (8) includes the entire exponential. Replacing
its unnormalized change by `−H` as in the real part of Eq. (5) costs a
controlled quadratic error in the predicted state. The normalizer in
both rules is exact.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open scoped ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The two real fitting problems for a local QITE step. -/
inductive FitRule where
  /-- Use the full finite displacement of Eq. (8). -/
  | finite
  /-- Use the symmetrized real equation derived from Eq. (5). -/
  | linear

/-- Local matrix before normalization in the selected real fit. -/
def FitRule.input (rule : FitRule) (H : Matrix D D ℂ) (τ : ℝ) : Matrix D D ℂ :=
  match rule with
  | .finite => secant H τ
  | .linear => -H

/-- Twice the coefficient of the quadratic prediction error. The
prediction is tested once against each of the two competing pulses. -/
def FitRule.penalty : FitRule → ℝ
  | .finite => 0
  | .linear => Real.exp 1

theorem FitRule.input_hermitian (rule : FitRule) {H : Matrix D D ℂ}
    (hh : H.IsHermitian) (τ : ℝ) : (rule.input H τ).IsHermitian := by
  cases rule
  · exact secant_hermitian hh τ
  · exact hh.neg

theorem FitRule.input_bound (rule : FitRule) {H : Matrix D D ℂ} {τ : ℝ}
    (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) : ‖rule.input H τ‖ ≤ Real.exp (1/2) := by
  cases rule
  · exact secant_bound hH ht
  · rw [FitRule.input, norm_neg]
    exact hH.trans (Real.one_le_exp (by norm_num))

variable {ι E : Type} [Fintype ι] [Fintype E] [DecidableEq E]
    [DecidableEq ι] [Nonempty ι]
    {ψ : State ι} {H : Matrix D D ℂ} {τ : ℝ}

private theorem zero_step {J : Type} [Fintype J] [DecidableEq J] (G : Matrix J J ℂ)
    {φ : State J} (hφ : ‖φ‖ = 1) : imaginaryStep G 0 φ = φ := by
  simp [imaginaryStep, normalize, NormedSpace.exp_zero, act_one, hφ]

private theorem predicted_linear (e : ι ≃ E × D) (hψ : ‖ψ‖ = 1)
    (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) :
    let ρ := density e ψ
    let Δ := change e ψ (scaledTarget H τ ρ (-H)) (parallelTerm H τ ρ)
    ‖imaginaryStep (lift e H) τ ψ - (ψ + (τ:ℂ) • Δ)‖ ≤ Real.exp 1 * τ^2 / 2 := by
  intro ρ Δ
  by_cases h0 : τ = 0
  · simp [h0, zero_step _ hψ]
  let c := normalizer H τ ρ
  let G := lift e H
  have hi : imaginaryStep G τ ψ = (c:ℂ)⁻¹ • act (filterOp G τ) ψ := by
    dsimp only [c, ρ]
    rw [normalizer_eq]
    rfl
  have he : ψ + (τ:ℂ) • Δ = (c:ℂ)⁻¹ • (ψ - (τ:ℂ) • act G ψ) := by
    have hp : (τ:ℂ) * (parallelTerm H τ ρ:ℂ) = (c:ℂ)⁻¹ - 1 := by
      rw [parallelTerm, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_inv, Complex.ofReal_inv, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0), one_mul]
    dsimp only [Δ, change, scaledTarget]
    rw [← Complex.coe_smul, Complex.ofReal_inv, map_smul, map_neg, applied_eq,
      smul_add, smul_smul, hp]
    dsimp only [c, G]
    module
  have hb := (lift_norm e H).trans hH
  have hτ := mul_le_of_le_one_right (abs_nonneg τ) hb
  have hm : Real.exp (|τ| * ‖G‖) * (|τ| * ‖G‖)^2 / 2 ≤ Real.exp (1/2) * τ^2 / 2 := by
    have hs : (|τ| * ‖G‖)^2 ≤ τ^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hτ 2
    exact div_le_div_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr (hτ.trans ht))
      hs (sq_nonneg _) (Real.exp_pos _).le) (by norm_num)
  have h := (NormWeight.first_order G τ hψ).trans hm
  have hc : 0 < c := normalizer_pos e H τ hψ
  rw [he, show imaginaryStep (lift e H) τ ψ = _ from hi, ← smul_sub,
    norm_smul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  refine (mul_le_mul (normalizer_inverse e hψ hH ht) h (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [show Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) from by
    rw [← Real.exp_add]; norm_num]
  ring

/-- Applying one linear prediction to the true joint state has zero
residual for the finite target and at most `eτ²/2` residual for the
main-text first-order target. -/
theorem prediction_error (rule : FitRule) (e : ι ≃ E × D) (hψ : ‖ψ‖ = 1)
    (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) :
    let ρ := density e ψ
    let Δ := change e ψ (scaledTarget H τ ρ (rule.input H τ)) (parallelTerm H τ ρ)
    ‖imaginaryStep (lift e H) τ ψ - (ψ + (τ:ℂ) • Δ)‖ ≤ rule.penalty * τ^2 / 2 := by
  cases rule
  · dsimp only [FitRule.input, FitRule.penalty]
    rw [← displacement_eq]
    by_cases h0 : τ = 0
    · simp [h0, zero_step _ hψ]
    rw [FitDirection.displacement, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0),
      one_smul, add_sub_cancel, sub_self, norm_zero, zero_mul, zero_div]
  · exact predicted_linear e hψ hH ht

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
