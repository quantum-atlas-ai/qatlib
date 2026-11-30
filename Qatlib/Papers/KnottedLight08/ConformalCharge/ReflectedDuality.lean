/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.KnottedLight08.HopfField.RanadaBateman
public import Qatlib.Papers.KnotLight13.TorusFamily.BatemanConformalCharges

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hopf field charge densities as time-reflected Bateman charge densities

[IrvineBouwmeester2008KnottedLight], Table 1, p. 717,
[DOI](https://doi.org/10.1038/nphys1056).
The complex Riemann–Silberstein field of equation (2) of that paper equals
`i/(2π)` times the time-reflected, complex-conjugated unit-power Bateman field
of [Kedia2013TyingKnots]. Real and imaginary parts therefore exchange the
electric and magnetic fields. This module turns the identification into
pointwise identities between the stress-energy charge densities of the two
fields: the density of the Hopf field at time `t` is a signed multiple of the
Bateman density at time `-t`. The integrated charges are computed in
`Qatlib.Papers.KnottedLight08.ConformalCharge.TableOneCharges`.
Only the free-space Maxwell solution of equation (2) is treated.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.KnottedLight08.ConformalCharge

open MeasureTheory
open scoped ComplexConjugate
open Qatlib.Papers.KnottedLight08.HopfField (cross3 dot3 squaredLength ranadaE ranadaB
  ranadaField ranadaField_eq_bateman ranadaE_im ranadaB_im)
open Qatlib.Papers.KnotLight13.TorusFamily (rationalPowerField rationalField
  rationalPowerField_eq rationalPowerFactor BatemanChargeKind maxwellChargeDensity
  batemanChargeDensity batemanEnergyDensity batemanFlux batemanCartesianCoordinates
  integrable_and_conserved_batemanCharge integrable_and_conserved_batemanEnergy)

/-! ### The duality between the two Hopf fields -/

/-- The real electric field of the Hopf construction on a Cartesian slice. -/
noncomputable def ranadaElectricField (t : ℝ) (s : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  fun j => (ranadaE s.1 s.2.1 s.2.2 t j).re

/-- The real magnetic field of the Hopf construction on a Cartesian slice. -/
noncomputable def ranadaMagneticField (t : ℝ) (s : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  fun j => (ranadaB s.1 s.2.1 s.2.2 t j).re

/-- Raising the Bateman potentials to their first powers leaves the field
unchanged, so the unit-power family member is the base Bateman field. -/
theorem rationalPowerField_one_one (x y z t : ℝ) :
    rationalPowerField 1 1 x y z t = rationalField x y z t := by
  funext j
  rw [rationalPowerField_eq]
  have hf : rationalPowerFactor 1 1 x y z t = 1 := by
    simp [rationalPowerFactor]
  simp only [hf, one_mul]

/-- The reflected unit-power Bateman field has real part `2π` times the
Rañada magnetic field and imaginary part `2π` times the Rañada electric
field of equation (2), both evaluated at the original time. -/
theorem rationalPowerField_one_one_eq_ranada (s : ℝ × ℝ × ℝ) (t : ℝ) (j : Fin 3) :
    rationalPowerField 1 1 s.1 s.2.1 s.2.2 (-t) j =
      (2 * (Real.pi : ℂ)) *
        ((ranadaMagneticField t s j : ℝ) + Complex.I * (ranadaElectricField t s j : ℝ)) := by
  rw [rationalPowerField_one_one]
  have h := ranadaField_eq_bateman s.1 s.2.1 s.2.2 t j
  have hE : ranadaE s.1 s.2.1 s.2.2 t j = ((ranadaElectricField t s j : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [ranadaElectricField] using ranadaE_im s.1 s.2.1 s.2.2 t j
  have hB : ranadaB s.1 s.2.1 s.2.2 t j = ((ranadaMagneticField t s j : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [ranadaMagneticField] using ranadaB_im s.1 s.2.1 s.2.2 t j
  simp only [ranadaField, hE, hB] at h
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have step : Complex.I * conj (rationalField s.1 s.2.1 s.2.2 (-t) j) =
      (2 * (Real.pi : ℂ)) *
        ((ranadaElectricField t s j : ℝ) + Complex.I * (ranadaMagneticField t s j : ℝ)) := by
    have hm : Complex.I * conj (rationalField s.1 s.2.1 s.2.2 (-t) j) =
        (2 * (Real.pi : ℂ)) *
          (Complex.I / (2 * (Real.pi : ℂ)) *
            conj (rationalField s.1 s.2.1 s.2.2 (-t) j)) := by
      field_simp
    rw [hm, h]
  have hre := congrArg Complex.re step
  have him := congrArg Complex.im step
  simp [Complex.mul_re] at hre
  simp [Complex.mul_im] at him
  rw [Complex.ext_iff]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  constructor <;> linarith

/-- The real part of the reflected unit-power Bateman field is the scaled
Rañada magnetic field. -/
theorem rationalPowerField_one_one_re (t : ℝ) (s : ℝ × ℝ × ℝ) (j : Fin 3) :
    (rationalPowerField 1 1 s.1 s.2.1 s.2.2 (-t) j).re =
      2 * Real.pi * ranadaMagneticField t s j := by
  rw [rationalPowerField_one_one_eq_ranada]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

/-- The imaginary part of the reflected unit-power Bateman field is the scaled
Rañada electric field. -/
theorem rationalPowerField_one_one_im (t : ℝ) (s : ℝ × ℝ × ℝ) (j : Fin 3) :
    (rationalPowerField 1 1 s.1 s.2.1 s.2.2 (-t) j).im =
      2 * Real.pi * ranadaElectricField t s j := by
  rw [rationalPowerField_one_one_eq_ranada]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

/-! ### Energy and momentum densities -/

/-- The energy density of Table 1, `½(E·E + B·B)`, for the Hopf field. -/
noncomputable def ranadaEnergyDensity (t : ℝ) (s : ℝ × ℝ × ℝ) : ℝ :=
  (squaredLength (ranadaElectricField t s) + squaredLength (ranadaMagneticField t s)) / 2

/-- The momentum density of Table 1, the Poynting vector `E × B` of the Hopf
field. -/
noncomputable def ranadaPoynting (t : ℝ) (s : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  cross3 (ranadaElectricField t s) (ranadaMagneticField t s)

/-- The first component of a cross product. -/
private theorem cross3_apply_zero (u v : Fin 3 → ℝ) (h : 0 < 3) :
    cross3 u v ⟨0, h⟩ = u 1 * v 2 - u 2 * v 1 := rfl

/-- The second component of a cross product. -/
private theorem cross3_apply_one (u v : Fin 3 → ℝ) (h : 1 < 3) :
    cross3 u v ⟨1, h⟩ = u 2 * v 0 - u 0 * v 2 := rfl

/-- The third component of a cross product. -/
private theorem cross3_apply_two (u v : Fin 3 → ℝ) (h : 2 < 3) :
    cross3 u v ⟨2, h⟩ = u 0 * v 1 - u 1 * v 0 := rfl

/-- The energy density of the Hopf field at time `t` is the Bateman energy
density at the reflected time, scaled by the squared prefactor `(2π)⁻²`. -/
theorem ranadaEnergyDensity_eq (t : ℝ) (s : ℝ × ℝ × ℝ) :
    ranadaEnergyDensity t s = batemanEnergyDensity 1 1 (-t) s / (4 * Real.pi ^ 2) := by
  unfold ranadaEnergyDensity batemanEnergyDensity
  have hsum (j : Fin 3) : Complex.normSq (rationalPowerField 1 1 s.1 s.2.1 s.2.2 (-t) j) =
      (2 * Real.pi) ^ 2 * (ranadaElectricField t s j ^ 2 + ranadaMagneticField t s j ^ 2) := by
    rw [rationalPowerField_one_one_eq_ranada]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring
  simp only [Fin.sum_univ_three, squaredLength, dot3]
  rw [hsum 0, hsum 1, hsum 2]
  field_simp [show (4 : ℝ) * Real.pi ^ 2 ≠ 0 by positivity]
  ring

/-- The Poynting vector of the Hopf field at time `t` is minus the Bateman
Poynting vector at the reflected time, scaled by the squared prefactor
`(2π)⁻²`; the sign is the electric–magnetic exchange. -/
theorem ranadaPoynting_eq (t : ℝ) (s : ℝ × ℝ × ℝ) :
    ranadaPoynting t s = fun j => -(batemanFlux 1 1 (-t) s j / (4 * Real.pi ^ 2)) := by
  funext j
  have h2 : (4 : ℝ) * Real.pi ^ 2 ≠ 0 := by positivity
  have hre := rationalPowerField_one_one_re t s
  have him := rationalPowerField_one_one_im t s
  fin_cases j
  · simp only [ranadaPoynting, batemanFlux, cross3_apply_zero, hre, him]
    field_simp [h2]
    ring
  · simp only [ranadaPoynting, batemanFlux, cross3_apply_one, hre, him]
    field_simp [h2]
    ring
  · simp only [ranadaPoynting, batemanFlux, cross3_apply_two, hre, him]
    field_simp [h2]
    ring

/-- The energy density of the Hopf field is integrable on every time slice. -/
theorem integrable_ranadaEnergyDensity (t : ℝ) : Integrable (ranadaEnergyDensity t) := by
  refine ((integrable_and_conserved_batemanEnergy 1 1 (-t)).1.div_const
    (c := 4 * Real.pi ^ 2)).congr ?_
  exact Filter.Eventually.of_forall fun s => (ranadaEnergyDensity_eq t s).symm

/-- Every Poynting component of the Hopf field is integrable on every time
slice. -/
theorem integrable_ranadaPoynting (t : ℝ) (i : Fin 3) :
    Integrable (fun s : ℝ × ℝ × ℝ => ranadaPoynting t s i) := by
  have hb : Integrable (batemanFlux 1 1 (-t) · i) := by
    have h := (integrable_and_conserved_batemanCharge (.momentum i) 1 1 (-t)).1
    unfold batemanChargeDensity maxwellChargeDensity at h
    exact h
  refine (hb.div_const (c := 4 * Real.pi ^ 2)).neg.congr ?_
  exact Filter.Eventually.of_forall fun s => by
    simp only [ranadaPoynting_eq]
    rfl

/-! ### Charge densities -/

/-- The sign with which a Bateman charge density at the reflected time enters
the charge density of the Hopf field: the electric–magnetic exchange reverses
the Poynting vector and with it the momentum, angular momentum, dilation and
spatial special conformal densities, while energy, boost and time special
conformal densities keep their sign. -/
def ranadaChargeSign (c : BatemanChargeKind) : ℝ :=
  match c with
  | .boost _ | .conformalTime => 1
  | .momentum _ | .angularMomentum _ | .dilation | .conformalSpace _ => -1

/-- The conserved stress-energy charge density of the Hopf field, formed from
its energy and momentum densities by the same stress-energy convention as the
Bateman charge densities: momentum `E × B`, angular momentum `(E × B) × x`,
boost `xᵢ𝓔 − t(E × B)ᵢ`, dilation `x·(E × B) − t𝓔`, time special conformal
`(t² + |x|²)𝓔 − 2t x·(E × B)` and spatial special conformal
`(t² − |x|²)(E × B)ᵢ + 2xᵢ(x·(E × B) − t𝓔)`. -/
noncomputable def ranadaChargeDensity (c : BatemanChargeKind) (t : ℝ)
    (s : ℝ × ℝ × ℝ) : ℝ :=
  maxwellChargeDensity c t (batemanCartesianCoordinates s) (ranadaEnergyDensity t s)
    (ranadaPoynting t s)

/-- Reflecting the time and scaling the energy density and the momentum
density by a common factor changes each stress-energy charge density by the
same factor and by the sign of the charge. -/
theorem maxwellChargeDensity_reflected (c : BatemanChargeKind) (t : ℝ)
    (x : Fin 3 → ℝ) (u : ℝ) (S : Fin 3 → ℝ) (k : ℝ) :
    maxwellChargeDensity c t x (u / k) (fun j => -(S j / k)) =
      ranadaChargeSign c * maxwellChargeDensity c (-t) x u S / k := by
  cases c with
  | momentum i =>
      simp only [maxwellChargeDensity, ranadaChargeSign]
      ring
  | angularMomentum i =>
      fin_cases i
      · simp only [maxwellChargeDensity, ranadaChargeSign, cross3_apply_zero]
        ring
      · simp only [maxwellChargeDensity, ranadaChargeSign, cross3_apply_one]
        ring
      · simp only [maxwellChargeDensity, ranadaChargeSign, cross3_apply_two]
        ring
  | boost i =>
      simp only [maxwellChargeDensity, ranadaChargeSign]
      ring
  | dilation =>
      simp only [maxwellChargeDensity, ranadaChargeSign, dot3]
      ring
  | conformalTime =>
      simp only [maxwellChargeDensity, ranadaChargeSign, dot3]
      ring
  | conformalSpace i =>
      fin_cases i <;>
        simp only [maxwellChargeDensity, ranadaChargeSign, dot3] <;> ring

/-- The charge density of the Hopf field at time `t` is the signed Bateman
charge density of the unit-power field at the reflected time, scaled by the
squared prefactor `(2π)⁻²`. -/
theorem ranadaChargeDensity_eq (c : BatemanChargeKind) (t : ℝ) (s : ℝ × ℝ × ℝ) :
    ranadaChargeDensity c t s =
      ranadaChargeSign c * batemanChargeDensity c 1 1 (-t) s / (4 * Real.pi ^ 2) := by
  unfold ranadaChargeDensity batemanChargeDensity
  rw [ranadaEnergyDensity_eq, ranadaPoynting_eq]
  exact maxwellChargeDensity_reflected c t _ _ _ _

/-- Every stress-energy charge density of the Hopf field is integrable on
every time slice. -/
theorem integrable_ranadaChargeDensity (c : BatemanChargeKind) (t : ℝ) :
    Integrable (ranadaChargeDensity c t) := by
  refine (((integrable_and_conserved_batemanCharge c 1 1 (-t)).1.const_mul
    (ranadaChargeSign c)).div_const (c := 4 * Real.pi ^ 2)).congr ?_
  exact Filter.Eventually.of_forall fun s => (ranadaChargeDensity_eq c t s).symm

end Qatlib.Papers.KnottedLight08.ConformalCharge
