/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.KnotLight13.TorusFamily.PowerIntegralCurves
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Principal rational powers of the Bateman potentials

The rational pair in [Kedia2013TyingKnots], equation (5), gives the seed field.
The principal complex power is differentiable on the slit plane. On that
domain its chain rule scales all four partial derivatives of each potential
and preserves Bateman compatibility. The zero criterion is local to this
domain and permits arbitrary rational exponents, including zero.
-/

@[expose] public section

namespace Qatlib.Papers.KnotLight13.TorusFamily

open Qatlib.Papers.KnotLight13.TorusFamily
open Qatlib.Papers.KnottedLight08.HopfField (cross3)

/-- The complex derivative multiplier of the principal power of exponent p. -/
noncomputable def powerSlope (p : ℚ) (z : ℂ) : ℂ :=
  (p : ℂ) * z ^ ((p : ℂ) - 1)

/-- The principal rational-power chain rule along a real coordinate. -/
theorem hasDerivAt_fractional_power {f : ℝ → ℂ} {s : ℝ} {v : ℂ} (p : ℚ)
    (hf : HasDerivAt f v s) (hz : f s ∈ Complex.slitPlane) :
    HasDerivAt (fun u => f u ^ (p : ℂ)) (powerSlope p (f s) * v) s := by
  have outer := (Complex.hasStrictDerivAt_cpow_const (c := (p : ℂ)) hz).hasDerivAt
  simpa [Function.comp_def, powerSlope, smul_eq_mul, mul_comm] using outer.scomp s hf

/-- Spatial partial derivatives of a principal-power potential along the Cartesian axes. -/
noncomputable def fractionalGradient (f : ℝ → ℝ → ℝ → ℝ → ℂ) (p : ℚ)
    (x y z t : ℝ) : Fin 3 → ℂ :=
  ![deriv (fun u => f u y z t ^ (p : ℂ)) x,
    deriv (fun u => f x u z t ^ (p : ℂ)) y,
    deriv (fun u => f x y u t ^ (p : ℂ)) z]

/-- The true time partial derivative of a principal-power potential. -/
noncomputable def fractionalTimePartial (f : ℝ → ℝ → ℝ → ℝ → ℂ) (p : ℚ)
    (x y z t : ℝ) : ℂ :=
  deriv (fun u => f x y z u ^ (p : ℂ)) t

/-- All four partials of the first powered potential share the same multiplier. -/
theorem alpha_fractional_partials (p : ℚ) (x y z t : ℝ)
    (h : rationalAlpha x y z t ∈ Complex.slitPlane) :
    fractionalGradient rationalAlpha p x y z t =
      (fun j => powerSlope p (rationalAlpha x y z t) * alphaGradient x y z t j) ∧
    fractionalTimePartial rationalAlpha p x y z t =
      powerSlope p (rationalAlpha x y z t) * alphaTimePartial x y z t := by
  refine ⟨?_, (hasDerivAt_fractional_power p (hasDerivAt_rationalAlpha_t x y z t) h).deriv⟩
  funext j
  fin_cases j
  · exact (hasDerivAt_fractional_power p (hasDerivAt_rationalAlpha_x x y z t) h).deriv
  · exact (hasDerivAt_fractional_power p (hasDerivAt_rationalAlpha_y x y z t) h).deriv
  · exact (hasDerivAt_fractional_power p (hasDerivAt_rationalAlpha_z x y z t) h).deriv

/-- All four partials of the second powered potential share the same multiplier. -/
theorem beta_fractional_partials (q : ℚ) (x y z t : ℝ)
    (h : rationalBeta x y z t ∈ Complex.slitPlane) :
    fractionalGradient rationalBeta q x y z t =
      (fun j => powerSlope q (rationalBeta x y z t) * betaGradient x y z t j) ∧
    fractionalTimePartial rationalBeta q x y z t =
      powerSlope q (rationalBeta x y z t) * betaTimePartial x y z t := by
  refine ⟨?_, (hasDerivAt_fractional_power q (hasDerivAt_rationalBeta_t x y z t) h).deriv⟩
  funext j
  fin_cases j
  · exact (hasDerivAt_fractional_power q (hasDerivAt_rationalBeta_x x y z t) h).deriv
  · exact (hasDerivAt_fractional_power q (hasDerivAt_rationalBeta_y x y z t) h).deriv
  · exact (hasDerivAt_fractional_power q (hasDerivAt_rationalBeta_z x y z t) h).deriv

/-- The cross product of the actual gradients of the powered potentials. -/
noncomputable def fractionalPowerField (p q : ℚ) (x y z t : ℝ) : Fin 3 → ℂ :=
  cross3 (fractionalGradient rationalAlpha p x y z t)
    (fractionalGradient rationalBeta q x y z t)

/-- On both slit planes, the powered field is the seed field times the product
of the two complex derivative multipliers. -/
theorem fractional_power_field_eq (p q : ℚ) (x y z t : ℝ)
    (ha : rationalAlpha x y z t ∈ Complex.slitPlane)
    (hb : rationalBeta x y z t ∈ Complex.slitPlane) :
    fractionalPowerField p q x y z t = fun j =>
      (powerSlope p (rationalAlpha x y z t) * powerSlope q (rationalBeta x y z t)) *
        rationalField x y z t j := by
  rw [fractionalPowerField, (alpha_fractional_partials p x y z t ha).1,
    (beta_fractional_partials q x y z t hb).1]
  funext j
  fin_cases j <;> simp [cross3, rationalField] <;> ring

/-- The true space and time partials of the principal-power potentials satisfy
Bateman's component equation at every common slit-plane point. -/
theorem fractional_bateman_component (p q : ℚ) (x y z t : ℝ)
    (ha : rationalAlpha x y z t ∈ Complex.slitPlane)
    (hb : rationalBeta x y z t ∈ Complex.slitPlane) (j : Fin 3) :
    fractionalPowerField p q x y z t j = Complex.I *
      (fractionalTimePartial rationalAlpha p x y z t * fractionalGradient rationalBeta q x y z t j -
       fractionalTimePartial rationalBeta q x y z t * fractionalGradient rationalAlpha p x y z t j) := by
  obtain ⟨hga, hta⟩ := alpha_fractional_partials p x y z t ha
  obtain ⟨hgb, htb⟩ := beta_fractional_partials q x y z t hb
  rw [fractional_power_field_eq p q x y z t ha hb, hga, hgb, hta, htb,
    rationalField]
  dsimp only
  rw [bateman_rational_component]
  ring

/-- At a nonzero base, only the zero rational exponent has zero power slope. -/
theorem power_slope_eq_zero_iff (p : ℚ) {z : ℂ} (hz : z ≠ 0) :
    powerSlope p z = 0 ↔ p = 0 := by
  have hpow : z ^ ((p : ℂ) - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
  simp [powerSlope, hpow]

/-- The unpowered rational field is nonzero everywhere, as seen from its
electric component at unit exponents. -/
private theorem seed_field_ne_zero (x y z t : ℝ) : rationalField x y z t ≠ 0 := by
  have he := (powered_fields_nonzero_of_factor_ne_zero 1 1 x y z t
    (by simp [rationalPowerFactor])).1
  intro hz
  apply he
  rw [rationalPowerField_eq, hz]
  ext j
  simp [rationalPowerFactor]

/-- On the joint branch domain, the powered field vanishes exactly when
one exponent is zero. -/
theorem fractional_power_field_eq_zero_iff (p q : ℚ) (x y z t : ℝ)
    (ha : rationalAlpha x y z t ∈ Complex.slitPlane)
    (hb : rationalBeta x y z t ∈ Complex.slitPlane) :
    fractionalPowerField p q x y z t = 0 ↔ p = 0 ∨ q = 0 := by
  rw [fractional_power_field_eq p q x y z t ha hb]
  have hs :
      powerSlope p (rationalAlpha x y z t) * powerSlope q (rationalBeta x y z t) = 0 ↔
        p = 0 ∨ q = 0 := by
    rw [mul_eq_zero, power_slope_eq_zero_iff p (Complex.slitPlane_ne_zero ha),
      power_slope_eq_zero_iff q (Complex.slitPlane_ne_zero hb)]
  rw [← hs]
  constructor
  · intro hw
    by_contra h
    apply seed_field_ne_zero x y z t
    funext j
    exact (mul_eq_zero.mp (congrFun hw j)).resolve_left h
  · intro h
    funext j
    simp [h]

end Qatlib.Papers.KnotLight13.TorusFamily
