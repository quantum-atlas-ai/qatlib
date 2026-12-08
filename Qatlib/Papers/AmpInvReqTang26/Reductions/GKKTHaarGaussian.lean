/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public section

/-!
# Gaussian integrals for the Haar overlap calculation

The scalar and radial Gaussian integrals supply the two factors in the
Haar moment computation used in Section VII.D of
[Guţă, Kahn, Kueng, and Tropp](https://arxiv.org/abs/1809.11162v1).
The Gaussian is auxiliary to the calculation of a Haar moment.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- The unnormalized scalar complex Gaussian has its p-th squared-radius moment π p!. -/
theorem gkkt_complex_gaussian_moment (p : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ (2 * p) * Real.exp (-(‖z‖ ^ 2))) = Real.pi * p.factorial := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := ↑(2 * p))
    (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  rw [show ((↑(2 * p) : ℝ) + 2) / 2 = (p : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  norm_num at h ⊢
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- The Gaussian times any nonnegative even radial power is integrable on a real vector space
of positive even dimension, for every additive Haar normalization. -/
theorem gkkt_radial_gaussian_integrable (μ : Measure E) [μ.IsAddHaarMeasure]
    (d p : ℕ) (hd : Module.finrank ℝ E = 2 * (d + 1)) :
    Integrable (fun x : E => ‖x‖ ^ (2 * p) * Real.exp (-(‖x‖ ^ 2))) μ := by
  let e : ℕ := 2 * (d + 1) - 1
  rw [integrable_fun_norm_addHaar μ (f := fun r : ℝ => r ^ (2 * p) * Real.exp (-(r ^ 2)))]
  simp only [hd, smul_eq_mul]
  apply (integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := (↑(e + 2 * p) : ℝ))
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) (by norm_num)).congr_fun _ measurableSet_Ioi
  intro r _
  simp only [Real.rpow_natCast, Real.rpow_two, pow_add, e, mul_assoc]

/-- The factorial radial Gaussian integral in real dimension 2(d+1), for the given Haar
normalization. Its prefactor depends on the unit ball mass and cancels in moment ratios. -/
theorem gkkt_radial_gaussian_moment (μ : Measure E) [μ.IsAddHaarMeasure]
    (d p : ℕ) (hd : Module.finrank ℝ E = 2 * (d + 1)) :
    (∫ x : E, ‖x‖ ^ (2 * p) * Real.exp (-(‖x‖ ^ 2)) ∂μ) =
      (d + 1 : ℝ) * μ.real (Metric.ball 0 1) * (d + p).factorial := by
  let e : ℕ := 2 * (d + 1) - 1
  rw [integral_fun_norm_addHaar μ (fun r : ℝ => r ^ (2 * p) * Real.exp (-(r ^ 2)))]
  simp only [hd, nsmul_eq_mul, smul_eq_mul]
  have hr : (∫ r : ℝ in Ioi 0, r ^ e * (r ^ (2 * p) * Real.exp (-(r ^ 2)))) =
      (1 / 2 : ℝ) * (d + p).factorial := by
    simp_rw [← mul_assoc, ← pow_add]
    have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (↑(e + 2 * p) : ℝ))
      (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
    have he : e + 2 * p + 1 = 2 * (d + p + 1) := by dsimp [e]; omega
    have hcast : ((↑(e + 2 * p) : ℝ) + 1) / 2 = (↑(d + p) : ℝ) + 1 := by
      have he' := congrArg (fun n : ℕ => (n : ℝ)) he
      push_cast at he' ⊢
      linarith
    rw [hcast, Real.Gamma_nat_eq_factorial] at h
    simp only [Real.rpow_natCast, Real.rpow_two] at h
    norm_num at h ⊢
    exact h
  rw [hr]
  push_cast
  ring

end Qatlib.Papers.AmpInvReqTang26.Reductions
