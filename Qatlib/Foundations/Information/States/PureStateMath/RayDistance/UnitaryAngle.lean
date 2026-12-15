/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.RayDistance.ProjectorGeometry
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Wootters angle along unitary motion

The angle to a fixed unit state is differentiable at interior overlaps. The binary
measurement onto that state gives four times the squared angular derivative, whereas
the pure-state quantum Fisher information uses the full horizontal tangent. For
Schrödinger motion with a self-adjoint generator and units with ℏ = 1, the latter is four
times the centered second moment. The angle and evolution are those of equations
(4) and (5) in [Zwierz, Pérez-Delgado and Kok](https://arxiv.org/abs/1004.3944v3).
The derivative and binary Fisher formulas apply at regular overlaps.
-/

@[expose] public section

namespace Qatlib.Foundations.PureStateMath.RayDistance.UnitaryAngle

open scoped InnerProductSpace ComplexConjugate
open Qatlib.Foundations.PureStateMath.RayDistance.PhaseGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The derivative of the Born probability for the reference ray is twice the real
pairing of the overlap and its derivative. -/
theorem has_deriv_at_overlap_sq (u : E) {ψ : ℝ → E} {d : E} {t : ℝ}
    (hψ : HasDerivAt ψ d t) :
    HasDerivAt (fun s => ‖⟪u, ψ s⟫_ℂ‖ ^ 2)
      (2 * (conj ⟪u, ψ t⟫_ℂ * ⟪u, d⟫_ℂ).re) t := by
  have h := (hasDerivAt_const t u).inner ℂ hψ
  simpa [RCLike.inner_apply, mul_comm] using h.norm_sq

/-- The actual Wootters angle has the overlap chain-rule derivative at strictly interior
overlaps. -/
theorem has_deriv_at_wootters_angle (u : E) {ψ : ℝ → E} {d : E} {t : ℝ}
    (hψ : HasDerivAt ψ d t) (hpos : 0 < ‖⟪u, ψ t⟫_ℂ‖) (hlt : ‖⟪u, ψ t⟫_ℂ‖ < 1) :
    HasDerivAt (fun s => woottersAngle u (ψ s))
      (-(conj ⟪u, ψ t⟫_ℂ * ⟪u, d⟫_ℂ).re /
        (‖⟪u, ψ t⟫_ℂ‖ * Real.sqrt (1 - ‖⟪u, ψ t⟫_ℂ‖ ^ 2))) t := by
  let r := ‖⟪u, ψ t⟫_ℂ‖
  let b := (conj ⟪u, ψ t⟫_ℂ * ⟪u, d⟫_ℂ).re
  have hr : 0 < r := hpos
  have h := (has_deriv_at_overlap_sq u hψ).sqrt (pow_ne_zero 2 hpos.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  have hm : r ≠ -1 := by linarith
  have h' := (Real.hasDerivAt_arccos hm hlt.ne).comp t h
  change HasDerivAt (fun s => woottersAngle u (ψ s)) _ t at h'
  convert h' using 1
  change -b / (r * Real.sqrt (1 - r ^ 2)) =
    -(1 / Real.sqrt (1 - r ^ 2)) * (2 * b / (2 * r))
  have hsq : r ^ 2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ hr.le zero_le_one).2 hlt
  field_simp [hr.ne', (Real.sqrt_pos.mpr (sub_pos.mpr hsq)).ne']

/-- The classical Fisher information of a binary measurement at interior success
probability, expressed in terms of the success probability and its derivative. -/
noncomputable def binaryFisherInformation (p dp : ℝ) : ℝ :=
  dp ^ 2 / p + dp ^ 2 / (1 - p)

/-- For the reference-projector measurement, binary Fisher information equals four
times the squared Wootters angular derivative at an interior overlap. -/
theorem binary_fisher_eq_four_angular_speed_sq (u : E) {ψ : ℝ → E} {d : E} {t : ℝ}
    (hψ : HasDerivAt ψ d t) (hpos : 0 < ‖⟪u, ψ t⟫_ℂ‖) (hlt : ‖⟪u, ψ t⟫_ℂ‖ < 1) :
    binaryFisherInformation (‖⟪u, ψ t⟫_ℂ‖ ^ 2)
      (deriv (fun s => ‖⟪u, ψ s⟫_ℂ‖ ^ 2) t) =
        4 * deriv (fun s => woottersAngle u (ψ s)) t ^ 2 := by
  rw [binaryFisherInformation, (has_deriv_at_overlap_sq u hψ).deriv,
    (has_deriv_at_wootters_angle u hψ hpos hlt).deriv]
  let r := ‖⟪u, ψ t⟫_ℂ‖
  let b := (conj ⟪u, ψ t⟫_ℂ * ⟪u, d⟫_ℂ).re
  have hr : 0 < r := hpos
  change (2 * b) ^ 2 / r ^ 2 + (2 * b) ^ 2 / (1 - r ^ 2) =
    4 * (-b / (r * Real.sqrt (1 - r ^ 2))) ^ 2
  have hp : 0 < 1 - r ^ 2 := by
    have hs := (sq_lt_sq₀ hr.le zero_le_one).2 hlt
    simpa only [one_pow] using sub_pos.mpr hs
  rw [div_pow, mul_pow r, Real.sq_sqrt hp.le]
  field_simp [hr.ne', hp.ne']
  ring

/-- The horizontal component of a tangent at a unit vector, with the vector's own
complex line removed. -/
noncomputable def horizontalPart (v d : E) : E := d - ⟪v, d⟫_ℂ • v

/-- The horizontal component is orthogonal to the reference unit vector. -/
theorem inner_horizontal_part {v : E} (hv : ‖v‖ = 1) (d : E) :
    ⟪v, horizontalPart v d⟫_ℂ = 0 := by
  simp [horizontalPart, inner_sub_right, inner_smul_right, hv]

/-- The squared horizontal speed is the squared tangent norm less its longitudinal
component. -/
theorem norm_horizontal_part_sq {v : E} (hv : ‖v‖ = 1) (d : E) :
    ‖horizontalPart v d‖ ^ 2 = ‖d‖ ^ 2 - ‖⟪v, d⟫_ℂ‖ ^ 2 := by
  rw [horizontalPart, norm_sub_sq (𝕜 := ℂ), norm_smul, hv, mul_one, inner_smul_right,
    ← inner_conj_symm d v, Complex.mul_conj, ← Complex.sq_norm]
  change ‖d‖ ^ 2 - 2 * ‖⟪v, d⟫_ℂ‖ ^ 2 + ‖⟪v, d⟫_ℂ‖ ^ 2 = _
  ring

/-- The squared norms of the projected and complementary components are the two
Born probabilities of the reference-projector measurement. -/
theorem projector_measurement_probabilities {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖InnerProductSpace.rankOne ℂ u u v‖ ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 ∧
      ‖v - InnerProductSpace.rankOne ℂ u u v‖ ^ 2 = 1 - ‖⟪u, v⟫_ℂ‖ ^ 2 := by
  constructor
  · rw [InnerProductSpace.rankOne_apply, norm_smul, hu, mul_one]
  · simpa only [InnerProductSpace.rankOne_apply, horizontalPart, hv, one_pow] using
      norm_horizontal_part_sq hu v

/-- Pure-state quantum Fisher information in the horizontal-tangent convention. -/
noncomputable def pureFisherInformation (v d : E) : ℝ := 4 * ‖horizontalPart v d‖ ^ 2

/-- A normalized tangent's angular speed is bounded by its horizontal speed, for
a fixed unit reference and strictly interior overlap. -/
theorem abs_deriv_wootters_angle_le {u : E} (hu : ‖u‖ = 1) {ψ : ℝ → E} {d : E} {t : ℝ}
    (hψ : HasDerivAt ψ d t) (hv : ‖ψ t‖ = 1) (htan : (⟪ψ t, d⟫_ℂ).re = 0)
    (hpos : 0 < ‖⟪u, ψ t⟫_ℂ‖) (hlt : ‖⟪u, ψ t⟫_ℂ‖ < 1) :
    |deriv (fun s => woottersAngle u (ψ s)) t| ≤ ‖horizontalPart (ψ t) d‖ := by
  let v := ψ t
  let z := ⟪u, v⟫_ℂ
  let w := horizontalPart v d
  have horth := inner_horizontal_part hv d
  have hrad : 0 < 1 - ‖z‖ ^ 2 := by
    simpa using sub_pos.mpr ((sq_lt_sq₀ hpos.le zero_le_one).2 hlt)
  have hnorm : ‖horizontalPart v u‖ = Real.sqrt (1 - ‖z‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_horizontal_part_sq hv, hu, one_pow,
      norm_inner_symm (𝕜 := ℂ) v u]
  have hinner : ⟪horizontalPart v u, w⟫_ℂ = ⟪u, w⟫_ℂ := by
    simp [horizontalPart, inner_sub_left, inner_smul_left, show ⟪v, w⟫_ℂ = 0 from horth]
  have hre : (conj z * ⟪u, d⟫_ℂ).re = (conj z * ⟪u, w⟫_ℂ).re := by
    have hprod : conj z * (⟪v, d⟫_ℂ * z) = (↑(‖z‖ ^ 2) : ℂ) * ⟪v, d⟫_ℂ := by
      rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
      ring
    rw [show ⟪u, w⟫_ℂ = ⟪u, d⟫_ℂ - ⟪v, d⟫_ℂ * z by
      simp [w, horizontalPart, inner_sub_right, inner_smul_right, z]]
    have hzero : ((↑(‖z‖ ^ 2) : ℂ) * ⟪v, d⟫_ℂ).re = 0 := by
      rw [Complex.mul_re, Complex.ofReal_im, show (⟪v, d⟫_ℂ).re = 0 from htan,
        mul_zero, zero_mul, sub_zero]
    rw [mul_sub, Complex.sub_re, hprod, hzero, sub_zero]
  have hb : |(conj z * ⟪u, d⟫_ℂ).re| ≤ ‖z‖ * Real.sqrt (1 - ‖z‖ ^ 2) * ‖w‖ := by
    rw [hre]
    calc
      _ ≤ ‖conj z * ⟪u, w⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ = ‖z‖ * ‖⟪horizontalPart v u, w⟫_ℂ‖ := by rw [norm_mul, Complex.norm_conj, hinner]
      _ ≤ ‖z‖ * (‖horizontalPart v u‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = _ := by rw [hnorm, mul_assoc]
  rw [(has_deriv_at_wootters_angle u hψ hpos hlt).deriv, abs_div, abs_neg,
    abs_of_pos (mul_pos hpos (Real.sqrt_pos.mpr hrad))]
  exact (div_le_iff₀ (mul_pos hpos (Real.sqrt_pos.mpr hrad))).2 (by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hb)

/-- The real expectation of the generator in the current state. -/
noncomputable def energyExpectation (H : E →L[ℂ] E) (v : E) : ℝ := (⟪v, H v⟫_ℂ).re

/-- The centered second moment of the generator in a unit state, using the true
Hilbert-space norm. -/
noncomputable def energyVariance (H : E →L[ℂ] E) (v : E) : ℝ :=
  ‖H v - (energyExpectation H v : ℂ) • v‖ ^ 2

/-- A symmetric generator has a real expectation in every state. -/
theorem inner_generator_eq_energy (H : E →L[ℂ] E) (hH : H.toLinearMap.IsSymmetric) (v : E) :
    ⟪v, H v⟫_ℂ = (energyExpectation H v : ℂ) := by
  have hs : conj ⟪v, H v⟫_ℂ = ⟪v, H v⟫_ℂ := by
    rw [inner_conj_symm]
    exact hH v v
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im hs
    rw [Complex.conj_im] at hi
    simp only [Complex.ofReal_im]
    linarith

/-- For a symmetric generator the variance is the second energy moment minus the squared
mean energy. -/
theorem energy_variance_eq (H : E →L[ℂ] E) (hH : H.toLinearMap.IsSymmetric)
    {v : E} (hv : ‖v‖ = 1) :
    energyVariance H v = (⟪v, H (H v)⟫_ℂ).re - energyExpectation H v ^ 2 := by
  have h := norm_horizontal_part_sq hv (H v)
  rw [horizontalPart, inner_generator_eq_energy H hH, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, ← inner_self_eq_norm_sq (𝕜 := ℂ) (H v),
    show ⟪H v, H v⟫_ℂ = ⟪v, H (H v)⟫_ℂ from hH v (H v)] at h
  exact h

/-- Adding a scalar to the Hamiltonian changes the unit state's mean energy by that scalar. -/
theorem energy_expectation_add_scalar (H : E →L[ℂ] E) (a : ℝ) {v : E} (hv : ‖v‖ = 1) :
    energyExpectation (H + (a : ℂ) • 1) v = energyExpectation H v + a := by
  change (⟪v, H v + (a : ℂ) • v⟫_ℂ).re = _
  rw [inner_add_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one hv, mul_one,
    Complex.add_re, Complex.ofReal_re, energyExpectation]

/-- Shifting the zero of energy leaves the unit state's variance unchanged. -/
theorem energy_variance_add_scalar (H : E →L[ℂ] E) (a : ℝ) {v : E} (hv : ‖v‖ = 1) :
    energyVariance (H + (a : ℂ) • 1) v = energyVariance H v := by
  rw [energyVariance, energyVariance, energy_expectation_add_scalar H a hv]
  congr 2
  simp only [add_apply, smul_apply, one_apply_eq_self, Complex.ofReal_add, add_smul]
  abel_nf

/-- Schrödinger velocity with generator `H` gives quantum Fisher information equal to
four times its energy variance. -/
theorem pure_fisher_eq_four_energy_variance (H : E →L[ℂ] E)
    (hH : H.toLinearMap.IsSymmetric) (v : E) :
    pureFisherInformation v (-Complex.I • H v) = 4 * energyVariance H v := by
  have he : horizontalPart v (-Complex.I • H v) =
      -Complex.I • (H v - (energyExpectation H v : ℂ) • v) := by
    rw [horizontalPart, inner_smul_right, inner_generator_eq_energy H hH, smul_sub, smul_smul]
  rw [pureFisherInformation, he, norm_smul, norm_neg, Complex.norm_I, one_mul, energyVariance]

/-- Along a unit-state Schrödinger trajectory at interior overlap, the binary measurement
Fisher information is bounded by four times the generator variance. -/
theorem binary_fisher_le_four_energy_variance {u : E} (hu : ‖u‖ = 1)
    (H : E →L[ℂ] E) (hH : H.toLinearMap.IsSymmetric) {ψ : ℝ → E} {t : ℝ}
    (hv : ‖ψ t‖ = 1) (hψ : HasDerivAt ψ (-Complex.I • H (ψ t)) t)
    (hpos : 0 < ‖⟪u, ψ t⟫_ℂ‖) (hlt : ‖⟪u, ψ t⟫_ℂ‖ < 1) :
    binaryFisherInformation (‖⟪u, ψ t⟫_ℂ‖ ^ 2)
      (deriv (fun s => ‖⟪u, ψ s⟫_ℂ‖ ^ 2) t) ≤ 4 * energyVariance H (ψ t) := by
  have ht : (⟪ψ t, -Complex.I • H (ψ t)⟫_ℂ).re = 0 := by
    rw [inner_smul_right, inner_generator_eq_energy H hH]
    simp [Complex.mul_re]
  have hb := abs_deriv_wootters_angle_le hu hψ hv ht hpos hlt
  have hs := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hb
  rw [sq_abs] at hs
  rw [binary_fisher_eq_four_angular_speed_sq u hψ hpos hlt,
    ← pure_fisher_eq_four_energy_variance H hH, pureFisherInformation]
  linarith

section Evolution

variable [CompleteSpace E]

/-- Constant-generator Schrödinger evolution in units with ℏ = 1. -/
noncomputable def schrodingerEvolution (H : E →L[ℂ] E) (v : E) (t : ℝ) : E :=
  NormedSpace.exp (t • (-Complex.I • H)) v

/-- The exponential of the skew-adjoint generator preserves the norm of every state. -/
theorem norm_schrodinger_evolution (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (v : E) (t : ℝ) :
    ‖schrodingerEvolution H v t‖ = ‖v‖ := by
  have hi : -Complex.I ∈ skewAdjoint ℂ := by
    simp [skewAdjoint.mem_iff]
  have hskew : -Complex.I • H ∈ skewAdjoint (E →L[ℂ] E) :=
    hH.smul_mem_skewAdjoint hi
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hU : NormedSpace.exp (t • (-Complex.I • H)) ∈ unitary (E →L[ℂ] E) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t hskew)
  exact ContinuousLinearMap.norm_map_of_mem_unitary hU v

/-- The derivative of the actual exponential orbit solves the Schrödinger equation. -/
theorem has_deriv_at_schrodinger_evolution (H : E →L[ℂ] E) (v : E) (t : ℝ) :
    HasDerivAt (schrodingerEvolution H v) (-Complex.I • H (schrodingerEvolution H v t)) t := by
  let evaluate : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ
  exact evaluate.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (-Complex.I • H) t)

end Evolution

end Qatlib.Foundations.PureStateMath.RayDistance.UnitaryAngle
