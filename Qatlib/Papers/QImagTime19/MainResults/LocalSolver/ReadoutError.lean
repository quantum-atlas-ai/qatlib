/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.DomainInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Input error of the local polar optimization

Reconstructing a local density need not give a positive or even
Hermitian matrix. We compare the estimated gate with every exact
competitor in the physical update of Eq. (35) of arXiv:1901.07653v3.
Only the input matrix error in the full trace norm is needed. The
normalization estimate uses the true state, never the noisy matrix.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter

universe u
variable {ι E D : Type u} [Fintype ι] [Fintype E] [Fintype D]

variable [DecidableEq D] [Nonempty D]

/-- Lipschitz continuity of every local score, uniformly over the unitary.
The trace distance convention of this paper has no factor of one half. -/
theorem score_stability (H : Matrix D D ℂ) (τ : ℝ) (ρ σ : Matrix D D ℂ)
    (U : Matrix.unitaryGroup D ℂ) :
    |score H τ ρ U - score H τ σ U| ≤ traceDist ρ σ * ‖filterOp H τ‖ := by
  let X := (ρ - σ) * (filterOp H τ)ᴴ
  rw [score, score, cross, cross, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub,
    ← Matrix.sub_mul, traceDist, RegisterAlignment.same_norm]
  refine (Complex.abs_re_le_norm _).trans ((Matrix.abs_trace_le_traceNorm _).trans ?_)
  have he := (Matrix.traceNorm_mul_le_opNorm_traceNorm U.val X)
  rw [CStarRing.norm_of_mem_unitary U.property, one_mul] at he
  exact he.trans ((Matrix.traceNorm_mul_le_traceNorm_opNorm (ρ-σ) (filterOp H τ)ᴴ).trans_eq
    (by rw [Matrix.l2_opNorm_conjTranspose]))

/-- Optimizing a perturbed domain matrix loses at most twice its test error. -/
theorem score_loss (H : Matrix D D ℂ) (τ : ℝ) {ρ σ : Matrix D D ℂ}
    (U : Matrix.unitaryGroup D ℂ) {η : ℝ} (he : traceDist ρ σ ≤ η) :
    score H τ σ U - score H τ σ (gate H τ ρ) ≤ 2 * η * ‖filterOp H τ‖ := by
  have h := score_le H τ ρ U
  have h₁ := (abs_le.mp (score_stability H τ ρ σ U)).1
  have h₂ := (abs_le.mp (score_stability H τ ρ σ (gate H τ ρ))).2
  linarith only [h, h₁, h₂, mul_le_mul_of_nonneg_right he (norm_nonneg (filterOp H τ))]

variable [DecidableEq ι] [Nonempty ι]

omit [Fintype D] [DecidableEq D] [Nonempty D] in
/-- The exact post-filter norm has a uniform reciprocal bound in the
step-size regime of the correlation theorem. -/
theorem inverse_bound {H : Matrix ι ι ℂ} {τ : ℝ}
    (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) {ψ : State ι} (hψ : ‖ψ‖ = 1) :
    1 ≤ Real.exp (1/2) * ‖act (filterOp H τ) ψ‖ := by
  have h : ‖act (filterOp H (-τ)) (act (filterOp H τ) ψ)‖ ≤
      ‖filterOp H (-τ)‖ * ‖act (filterOp H τ) ψ‖ := Matrix.l2_opNorm_mulVec _ _
  rw [← act_mul, invert, act_one, hψ] at h
  exact h.trans (mul_le_mul_of_nonneg_right (filter_norm hH (by rwa [abs_neg])) (norm_nonneg _))

variable [DecidableEq E]

/-- Excess squared Euclidean error relative to *any* true domain
unitary. The estimate `ρ` is an arbitrary complex matrix. -/
theorem excess_sq (e : ι ≃ E × D) {H : Matrix D D ℂ} {τ : ℝ}
    (hH : ‖lift e H‖ ≤ 1) (ht : |τ| ≤ 1/2) {ψ : State ι} (hψ : ‖ψ‖ = 1)
    {ρ : Matrix D D ℂ} {η : ℝ} (hρ : traceDist ρ (density e ψ) ≤ η)
    {V : Matrix ι ι ℂ} (hV : LocalUnitary e V) :
    ‖imaginaryStep (lift e H) τ ψ - act (lift e (gate H τ ρ).val) ψ‖^2 ≤
      ‖imaginaryStep (lift e H) τ ψ - act V ψ‖^2 + 4 * Real.exp 1 * η := by
  obtain ⟨U,hu,rfl⟩ := hV
  let W : Matrix.unitaryGroup D ℂ := ⟨U,hu⟩
  have hh := block_norm e (e (Classical.arbitrary ι)).1 (lift e H)
  rw [block_lift] at hh
  have hη : 0 ≤ η := by
    rw [traceDist, RegisterAlignment.same_norm] at hρ
    exact (Matrix.traceNorm_nonneg _).trans hρ
  have h := (score_loss H τ W hρ).trans
    (mul_le_mul_of_nonneg_left (filter_norm (hh.trans hH) ht) (by positivity))
  have hp := normalizer_pos e H τ hψ
  have hx := inverse_bound hH ht hψ
  rw [← normalizer_eq] at hx
  have hc : score H τ (density e ψ) W / normalizer H τ (density e ψ) -
      score H τ (density e ψ) (gate H τ ρ) / normalizer H τ (density e ψ) ≤
      2 * Real.exp 1 * η := by
    rw [← sub_div, div_le_iff₀ hp]
    refine h.trans ?_
    rw [show Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) from by
      rw [← Real.exp_add]; norm_num]
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * η * Real.exp (1/2))]
  rw [error_sq e H τ hψ, error_sq e H τ hψ W]
  linarith only [hc]

/-- The selected gate adds at most `2 √(e η)` to a certified step error
when the local trace-norm reconstruction error is at most `η`. -/
theorem excess (e : ι ≃ E × D) {H : Matrix D D ℂ} {τ : ℝ}
    (hH : ‖lift e H‖ ≤ 1) (ht : |τ| ≤ 1/2) {ψ : State ι} (hψ : ‖ψ‖ = 1)
    {ρ : Matrix D D ℂ} {η : ℝ} (hρ : traceDist ρ (density e ψ) ≤ η)
    {V : Matrix ι ι ℂ} (hV : LocalUnitary e V) :
    ‖imaginaryStep (lift e H) τ ψ - act (lift e (gate H τ ρ).val) ψ‖ ≤
      ‖imaginaryStep (lift e H) τ ψ - act V ψ‖ + 2 * Real.sqrt (Real.exp 1 * η) := by
  have hη : 0 ≤ η := by
    rw [traceDist, RegisterAlignment.same_norm] at hρ
    exact (Matrix.traceNorm_nonneg _).trans hρ
  apply le_of_sq_le_sq _ (by positivity)
  apply (excess_sq e hH ht hψ hρ hV).trans
  rw [add_sq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.exp 1 * η)]
  linarith only [show 0 ≤ 2 * ‖imaginaryStep (lift e H) τ ψ - act V ψ‖ *
    (2 * Real.sqrt (Real.exp 1 * η)) by positivity]

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
