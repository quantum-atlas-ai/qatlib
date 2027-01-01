/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.DBIPlane
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.EvolutionBridge
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact spectral rotation for QITE-DBI

Diagonalize the two-dimensional action of the frozen commutator,
keeping its zero-variance case. For an input of energy `E` and variance
`V`, the component at energy `λ` is multiplied by the real number
`cos(s√V) + s sinc(s√V) (E-λ)`. This identity holds at all real times.
The step here is Equation (59) of arXiv:2412.04554v2.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.DBIRotation

open Matrix
open Qatlib.Papers.ImagDBrak24.MainResults.DBIPlane
open Qatlib.Papers.AnalogDigital96.MainResults (matrix_exp_mulVec_of_eigen)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Zero energy variance means that the exact rotation fixes the input. -/
theorem stationary (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ)
    (hv : energyVariance lam ψ = 0) (s : ℝ) :
    tangent lam ψ = 0 ∧ dbiStep lam s ψ = ψ := by
  have ht : tangent lam ψ = 0 := by
    funext i
    have hl : Complex.normSq (tangent lam ψ i) ≤ normSq (tangent lam ψ) :=
      Finset.single_le_sum (f := fun j => Complex.normSq (tangent lam ψ j))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [tangent_norm lam hψ, hv] at hl
    exact Complex.normSq_eq_zero.mp (le_antisymm hl (Complex.normSq_nonneg _))
  refine ⟨ht, ?_⟩
  have he := matrix_exp_mulVec_of_eigen ((s : ℂ) • generator lam ψ) ψ 0 (by
    rw [smul_mulVec, generator_state lam hψ, ht, smul_zero, zero_smul])
  rw [Complex.exp_zero, one_smul] at he
  exact he

private theorem eigen (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ)
    (s : ℝ) (d : ℂ) (hd : d ^ 2 = -(energyVariance lam ψ : ℂ)) :
    realEvolve (generator lam ψ) s *ᵥ (d • ψ + tangent lam ψ) =
      Complex.exp (s * d) • (d • ψ + tangent lam ψ) := by
  apply matrix_exp_mulVec_of_eigen
  rw [smul_mulVec, mulVec_add, mulVec_smul, generator_state lam hψ, generator_tangent lam hψ,
    ← hd, pow_two]
  module

/-- The coefficient convention is continuous at zero time and zero variance. -/
theorem sin_sinc (s r : ℝ) : Real.sin (s * r) = r * (s * Real.sinc (s * r)) := by
  by_cases h : s * r = 0
  · rw [h, Real.sin_zero, Real.sinc_zero, mul_one, mul_comm r, h]
  rw [Real.sinc_of_ne_zero h, ← mul_assoc, mul_comm r, mul_div_cancel₀ _ h]

/-- The exact state is the rotation of the input and its initial velocity,
including the stationary case. -/
theorem rotate (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) (s : ℝ) :
    let r := Real.sqrt (energyVariance lam ψ)
    dbiStep lam s ψ = (Real.cos (s * r) : ℂ) • ψ +
      ((s * Real.sinc (s * r) : ℝ) : ℂ) • tangent lam ψ := by
  intro r
  rcases (energyVariance_nonneg lam hψ).eq_or_lt with h | h
  · obtain ⟨ht, hv⟩ := stationary lam hψ h.symm s
    simp [hv, ht, r, ← h]
  let d : ℂ := (r : ℂ) * Complex.I
  have hd : d ^ 2 = -(energyVariance lam ψ : ℂ) := by
    rw [show d = (r : ℂ) * Complex.I from rfl, mul_pow, Complex.I_sq,
      ← Complex.ofReal_pow, show r ^ 2 = energyVariance lam ψ from Real.sq_sqrt h.le, mul_neg_one]
  have hn : 2 * d ≠ 0 := by
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    exact mul_ne_zero (by norm_num) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)
  have hp := eigen lam hψ s d hd
  have hm := eigen lam hψ s (-d) (by rw [neg_sq, hd])
  have hsub := congrArg₂ (· - ·) hp hm
  rw [← mulVec_sub, show d • ψ + tangent lam ψ - (-d • ψ + tangent lam ψ) =
    (2 * d) • ψ by module, mulVec_smul] at hsub
  have ep : Complex.exp (s * d) =
      (Real.cos (s * r) : ℂ) + (Real.sin (s * r) : ℂ) * Complex.I := by
    rw [show (s : ℂ) * d = ((s * r : ℝ) : ℂ) * Complex.I by
      rw [Complex.ofReal_mul, mul_assoc], Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have em : Complex.exp (s * -d) =
      (Real.cos (s * r) : ℂ) - (Real.sin (s * r) : ℂ) * Complex.I := by
    rw [show (s : ℂ) * -d = -((s * r : ℝ) : ℂ) * Complex.I by
      simp only [d, Complex.ofReal_mul]; ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin,
      neg_mul, sub_eq_add_neg]
  rw [ep, em, sin_sinc, Complex.ofReal_mul] at hsub
  apply (smul_right_injective _ hn)
  dsimp only
  rw [show dbiStep lam s ψ = realEvolve (generator lam ψ) s *ᵥ ψ from rfl, hsub]
  unfold d
  module

/-- Exact multiplier of each spectral component of the initial state. -/
theorem component (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) (s : ℝ) (i : ι) :
    let x := s * Real.sqrt (energyVariance lam ψ)
    dbiStep lam s ψ i =
      ((Real.cos x + s * Real.sinc x * (expectedEnergy lam ψ - lam i) : ℝ) : ℂ) * ψ i := by
  rw [rotate lam hψ s]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tangent, Complex.ofReal_add,
    Complex.ofReal_mul, add_mul, mul_assoc]

/-- Squaring the real multiplier gives the exact Born update for every energy. -/
theorem probability (lam : ι → ℝ) {ψ : ι → ℂ} (hψ : IsState ψ) (s : ℝ) (i : ι) :
    let x := s * Real.sqrt (energyVariance lam ψ)
    weight (dbiStep lam s ψ) i =
      (Real.cos x + s * Real.sinc x * (expectedEnergy lam ψ - lam i)) ^ 2 * weight ψ i := by
  dsimp only
  unfold weight
  rw [component lam hψ s i, Complex.normSq_mul, Complex.normSq_ofReal, pow_two]

end Qatlib.Papers.ImagDBrak24.MainResults.DBIRotation
