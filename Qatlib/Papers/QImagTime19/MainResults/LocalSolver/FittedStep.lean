/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FitRules
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FitRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One actual pulse obtained by local QITE fitting

The real fitted pulse is compared with the optimal domain unitary on
the same physical input. Both costs in Eqs. (5) and (8) of
arXiv:1901.07653v3 lead to explicit second-order errors. Any bounded
normal solution with the same tangent can be substituted.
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
open Qatlib.Foundations.PureStateMath (HamiltonianEvolution hamiltonianEvolution_unitary)
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

/-- Coefficient of `τ²` in the local fit bound for a Hilbert space
of dimension `d`. The first-order rule adds `e` to the coefficient. -/
def FitRule.rate (rule : FitRule) (d : ℕ) : ℝ :=
  d * (Real.pi ^ 2 + Real.exp 1 ^ 2 / 2) + rule.penalty

theorem FitRule.rate_mono (rule : FitRule) : Monotone rule.rate := by
  intro i j hij
  unfold rate
  gcongr

variable [Nonempty D] {ι E : Type} [Fintype ι] [Fintype E] [DecidableEq E]
    [DecidableEq ι] [Nonempty ι] {ψ : State ι} {H A : Matrix D D ℂ} {β : ℝ} {n : ℕ}

omit [DecidableEq ι] [Nonempty ι] in
private theorem reference_pulse (e : ι ≃ E × D) (ψ : State ι) (hH : ‖H‖ ≤ 1)
    (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) :
    ∃ B : Matrix D D ℂ, B.IsHermitian ∧ ‖B‖ ≤ Real.pi * Real.sqrt (2 * Fintype.card D) ∧
      act (lift e (HamiltonianEvolution B (β/n))) ψ =
        act (lift e (gate H (β/n) (density e ψ)).val) ψ := by
  let ρ := density e ψ
  let A := generator H β n ρ
  let B := (-β⁻¹) • A
  have hr : ρ.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  obtain ⟨ha, hs, -, hu, -⟩ := bounded_generator hH hr hβ hn ht
  have hA : β = 0 → A = 0 := by
    intro h
    have h0 : ‖A‖ ≤ 0 := hs.trans (by rw [h, mul_zero])
    exact norm_eq_zero.mp (h0.antisymm (norm_nonneg _))
  have he : (-β) • B = A := by
    by_cases h : β = 0
    · rw [h, neg_zero, zero_smul, hA h]
    · rw [show B = (-β⁻¹) • A from rfl, smul_smul, neg_mul_neg, mul_inv_cancel₀ h, one_smul]
  refine ⟨B, ha.smul (k := -β⁻¹) (by simp [IsSelfAdjoint]), ?_, ?_⟩
  · by_cases h : β = 0
    · dsimp only [B]
      rw [hA h, smul_zero, norm_zero]
      positivity
    dsimp only [B]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr hβ)]
    refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hβ)).trans_eq ?_
    rw [mul_comm _ β, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
  · rw [fit_phase, he]
    exact act_eq_of_density e ψ hu

/-- One finite pulse for either least-squares rule. A bounded Hermitian
solution is interchangeable with the canonical solution on the tangent
space. The estimate controls its full exponential on the chosen state. -/
theorem fitted_step (rule : FitRule) (e : ι ≃ E × D) (hψ : ‖ψ‖ = 1)
    (hh : H.IsHermitian) (hH : ‖H‖ ≤ 1) (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n)
    (ha : A.IsHermitian) (hb : ‖A‖ ≤ Real.sqrt (Fintype.card D) * Real.exp 1)
    (he : tangent e ψ A = tangent e ψ
      (fit H (β/n) (density e ψ) (rule.input H (β/n)))) :
    let τ := β / n
    let φ := imaginaryStep (lift e H) τ ψ
    ‖φ - act (lift e (HamiltonianEvolution A τ)) ψ‖ ≤
      ‖φ - act (lift e (gate H τ (density e ψ)).val) ψ‖ + rule.rate (Fintype.card D) * τ^2 := by
  intro τ φ
  let ρ := density e ψ
  let X := rule.input H τ
  let Y := scaledTarget H τ ρ X
  let r := parallelTerm H τ ρ
  let Δ := change e ψ Y r
  have hτ : |τ| ≤ 1/2 := by
    dsimp only [τ]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  obtain ⟨B, hB, hsize, href⟩ := reference_pulse e ψ hH hβ hn ht
  have hmin : ‖Δ - tangent e ψ A‖ ≤ ‖Δ - tangent e ψ B‖ := by
    rw [he]
    exact tangent_minimum e ψ (target_hermitian H τ ρ (rule.input_hermitian hh τ)) r hB
  have h := compare_pulses e hψ ha hB (prediction_error rule e hψ hH hτ) hmin
  rw [show act (lift e (HamiltonianEvolution B τ)) ψ = _ from href] at h
  refine h.trans (add_le_add_right ?_ _)
  have hsq := add_le_add (pow_le_pow_left₀ (norm_nonneg A) hb 2)
    (pow_le_pow_left₀ (norm_nonneg B) hsize 2)
  refine le_trans (add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsq (sq_nonneg τ)) (by norm_num : (0:ℝ) ≤ 2)) _) ?_
  rw [FitRule.rate, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity),
    mul_pow Real.pi, Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

/-- The canonical local solution always obeys the hypotheses of the
finite-pulse comparison, even on a rank-deficient state. -/
theorem canonical_step (rule : FitRule) (e : ι ≃ E × D) (hψ : ‖ψ‖ = 1)
    (hh : H.IsHermitian) (hH : ‖H‖ ≤ 1) (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) :
    let τ := β / n
    let ρ := density e ψ
    let A := fit H τ ρ (rule.input H τ)
    let φ := imaginaryStep (lift e H) τ ψ
    A.IsHermitian ∧ ‖A‖ ≤ Real.sqrt (Fintype.card D) * Real.exp 1 ∧
    ‖φ - act (lift e (HamiltonianEvolution A τ)) ψ‖ ≤
      ‖φ - act (lift e (gate H τ ρ).val) ψ‖ + rule.rate (Fintype.card D) * τ^2 := by
  intro τ ρ A φ
  have hτ : |τ| ≤ 1/2 := by
    dsimp only [τ]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  have ha := fit_bound e hψ hH hτ (rule.input_hermitian hh τ) (rule.input_bound hH hτ)
  have hb := (spectral_operator_norm_le_frobenius _).trans ha.2
  exact ⟨ha.1, hb, fitted_step rule e hψ hh hH hβ hn ht ha.1 hb rfl⟩

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
