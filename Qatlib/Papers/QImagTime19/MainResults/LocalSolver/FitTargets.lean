/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.TangentFit
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.ReadoutError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two different right-hand sides for QITE fitting

The normalized finite displacement of Eq. (8) uses the exponential
secant. The main-text Eq. (5) uses `−H`. Both local matrices determine
real least-squares problems once divided by the same normalization
factor. The formulas below keep this distinction explicit.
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
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Finite difference of the unnormalized local filter. -/
def secant (H : Matrix D D ℂ) (τ : ℝ) : Matrix D D ℂ :=
  τ⁻¹ • (filterOp H τ - 1)

/-- Local target normalized by the exact pre-normalization norm. -/
def scaledTarget (H : Matrix D D ℂ) (τ : ℝ) (ρ X : Matrix D D ℂ) : Matrix D D ℂ :=
  (normalizer H τ ρ)⁻¹ • X

/-- The parallel component of the finite-step target. It drops out
of all normal equations against Hermitian generators. -/
def parallelTerm (H : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ) : ℝ :=
  τ⁻¹ * ((normalizer H τ ρ)⁻¹ - 1)

/-- Local generator from a specified unnormalized prediction `X`.
Use `secant H τ` for Eq. (8) and `−H` for the main-text real fit. -/
def fit (H : Matrix D D ℂ) (τ : ℝ) (ρ X : Matrix D D ℂ) : Matrix D D ℂ :=
  solve ρ (scaledTarget H τ ρ X)

theorem secant_hermitian {H : Matrix D D ℂ} (hh : H.IsHermitian) (τ : ℝ) :
    (secant H τ).IsHermitian := by
  have he : (filterOp H τ).IsHermitian :=
    (hh.smul (k := -τ) (by simp [IsSelfAdjoint])).exp
  exact (he.sub Matrix.isHermitian_one).smul (k := τ⁻¹) (by simp [IsSelfAdjoint])

theorem secant_bound {H : Matrix D D ℂ} {τ : ℝ} (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) :
    ‖secant H τ‖ ≤ Real.exp (1/2) := by
  by_cases h : τ = 0
  · simp [secant, h, (Real.exp_pos _).le]
  rw [secant, norm_smul, Real.norm_eq_abs, abs_inv, norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left (filter_distance hH τ) (by positivity : 0 ≤ |τ|⁻¹)).trans ?_
  rw [← mul_assoc, mul_comm _ (Real.exp _), mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr h),
    mul_one]
  exact Real.exp_le_exp.mpr ht

theorem target_hermitian (H : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ)
    {X : Matrix D D ℂ} (hx : X.IsHermitian) : (scaledTarget H τ ρ X).IsHermitian :=
  hx.smul (k := (normalizer H τ ρ)⁻¹) (by simp [IsSelfAdjoint])

variable {ι E : Type} [Fintype ι] [Fintype E] [DecidableEq E] [DecidableEq ι]

/-- The exact target of the finite displacement, with no neglected
normalization term. -/
theorem displacement_eq (e : ι ≃ E × D) (ψ : State ι) (H : Matrix D D ℂ) (τ : ℝ) :
    let ρ := density e ψ
    FitDirection.displacement ψ (lift e H) τ =
      change e ψ (scaledTarget H τ ρ (secant H τ)) (parallelTerm H τ ρ) := by
  intro ρ
  have he : imaginaryStep (lift e H) τ ψ =
      ((normalizer H τ ρ : ℂ)⁻¹) • applied e ψ (filterOp H τ) := by
    dsimp only [ρ]
    rw [normalizer_eq, applied_eq, ← filter_lift]
    rfl
  have ho : applied e ψ 1 = ψ := by rw [applied_eq, lift_one, act_one]
  rw [FitDirection.displacement, he, change, scaledTarget, secant, parallelTerm,
    ← Complex.coe_smul, ← Complex.coe_smul τ⁻¹, map_smul, map_smul, map_sub, ho]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  module

/-- The real first-order target used to test Eq. (5) has local matrix
`−H/√c`, where `c` is the squared pre-normalization norm. -/
theorem first_order_eq (e : ι ≃ E × D) (ψ : State ι) (H : Matrix D D ℂ) (τ r : ℝ) :
    FitDirection.firstOrder ψ (lift e H) (weight (lift e H) τ ψ) r =
      change e ψ (scaledTarget H τ (density e ψ) (-H)) r := by
  rw [change, scaledTarget, normalizer, density_weight, Complex.ofReal_re,
    ← Complex.coe_smul, Complex.ofReal_inv, map_smul, map_neg, applied_eq, smul_neg]
  exact sub_eq_add_neg _ _

variable [Nonempty ι]
    {H X : Matrix D D ℂ} {τ : ℝ} {ψ : State ι}

/-- Uniform reciprocal bound from local data. -/
theorem normalizer_inverse (e : ι ≃ E × D) (hψ : ‖ψ‖ = 1) (hH : ‖H‖ ≤ 1)
    (ht : |τ| ≤ 1/2) :
    (normalizer H τ (density e ψ))⁻¹ ≤ Real.exp (1/2) := by
  have h := inverse_bound ((lift_norm e H).trans hH) ht hψ
  rw [← normalizer_eq] at h
  exact (inv_le_iff_one_le_mul₀ (normalizer_pos e H τ hψ)).mpr h

/-- Both the finite secant and the first-order prediction satisfy the
input bound. Thus the selected generator is Hermitian with Frobenius norm
at most `e√D` for every rank of the input density. -/
theorem fit_bound (e : ι ≃ E × D) (hψ : ‖ψ‖ = 1) (hH : ‖H‖ ≤ 1)
    (ht : |τ| ≤ 1/2) (hx : X.IsHermitian) (hb : ‖X‖ ≤ Real.exp (1/2)) :
    (fit H τ (density e ψ) X).IsHermitian ∧
    spectralFrobenius (fit H τ (density e ψ) X) ≤ Real.sqrt (Fintype.card D) * Real.exp 1 := by
  have hr : (density e ψ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  obtain ⟨ha, -, he⟩ := solve_spec hr (target_hermitian H τ _ hx)
  refine ⟨ha, he.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))⟩
  rw [scaledTarget, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (normalizer_pos e H τ hψ).le)]
  refine (mul_le_mul (normalizer_inverse e hψ hH ht) hb
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  norm_num

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
