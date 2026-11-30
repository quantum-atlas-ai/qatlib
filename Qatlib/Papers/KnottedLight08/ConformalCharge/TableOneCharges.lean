/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.KnottedLight08.ConformalCharge.ReflectedDuality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The conserved charges of Table 1 for the Hopf field

[IrvineBouwmeester2008KnottedLight], Table 1 and the paragraph following it, p. 717,
[DOI](https://doi.org/10.1038/nphys1056).
Table 1 lists the energy, momentum, angular momentum, boost, special conformal
and dilation charges of the Hopf field of equation (2), divided by the energy:
`1`, `(0, 0, 1/2)`, `(0, 0, -1/2)`, `(0, 0, 0)`, `1`, `(0, 0, 1/2)` and `0`.
The relation to the time-reflected unit-power Bateman field transports the
conserved stress-energy charges of [Kedia2013TyingKnots] to the Hopf field at
scale `a = 1`. Each integrated charge component is an integer multiple of
half the energy and has the listed normalized value at every real time.
The total four-momentum is timelike, the condition for a rest frame.

The spatial integrals of the two printed special conformal densities agree
with the conserved charges at time zero. At other times the printed time
and axial spatial integrals differ by the terms computed below.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.KnottedLight08.ConformalCharge

open MeasureTheory
open Qatlib.Papers.KnottedLight08.HopfField (dot3 squaredLength)
open Qatlib.Papers.KnotLight13.TorusFamily (BatemanChargeKind maxwellChargeDensity
  batemanCartesianCoordinates batemanCharge batemanChargeDensity batemanEnergy batemanEnergyDensity
  batemanInitialEnergy batemanNormalizedCharge
  integrable_and_conserved_batemanCharge integrable_and_conserved_batemanEnergy
  batemanCharge_div_energy batemanInitialEnergy_pos)

/-! ### Integrated charges -/

/-- The energy of the Hopf field on a time slice: the integral of the Table 1
energy density over the whole slice. -/
noncomputable def ranadaEnergy (t : ℝ) : ℝ :=
  ∫ s : ℝ × ℝ × ℝ, ranadaEnergyDensity t s

/-- A stress-energy charge of the Hopf field on a time slice: the integral of
the charge density over the whole slice. -/
noncomputable def ranadaCharge (c : BatemanChargeKind) (t : ℝ) : ℝ :=
  ∫ s : ℝ × ℝ × ℝ, ranadaChargeDensity c t s

/-- The energy of the Hopf field is the initial energy of the unit-power
Bateman field scaled by the squared prefactor, so it does not depend on time. -/
theorem ranadaEnergy_eq (t : ℝ) :
    ranadaEnergy t = batemanInitialEnergy 1 1 / (4 * Real.pi ^ 2) := by
  unfold ranadaEnergy
  have hfun : (fun s : ℝ × ℝ × ℝ => ranadaEnergyDensity t s) =
      fun s : ℝ × ℝ × ℝ => batemanEnergyDensity 1 1 (-t) s / (4 * Real.pi ^ 2) :=
    funext fun s => ranadaEnergyDensity_eq t s
  rw [hfun]
  simp only [div_eq_inv_mul, integral_const_mul]
  have he := (integrable_and_conserved_batemanEnergy 1 1 (-t)).2
  unfold batemanEnergy at he
  rw [he]

/-- The energy of the Hopf field is strictly positive at every time. -/
theorem ranadaEnergy_pos (t : ℝ) : 0 < ranadaEnergy t := by
  rw [ranadaEnergy_eq]
  have hp : (0 : ℕ) < 1 := by decide
  have hq : (0 : ℕ) < 1 := by decide
  exact div_pos (batemanInitialEnergy_pos hp hq) (by positivity)

/-- The energy of the Hopf field never vanishes. -/
theorem ranadaEnergy_ne_zero (t : ℝ) : ranadaEnergy t ≠ 0 :=
  (ranadaEnergy_pos t).ne'

/-- The charge of the Hopf field is the signed conserved charge of the
unit-power Bateman field scaled by the squared prefactor, so it is conserved. -/
theorem ranadaCharge_eq (c : BatemanChargeKind) (t : ℝ) :
    ranadaCharge c t = ranadaChargeSign c * batemanCharge c 1 1 0 / (4 * Real.pi ^ 2) := by
  have h := integrable_and_conserved_batemanCharge c 1 1 (-t)
  unfold ranadaCharge
  have hfun : (fun s : ℝ × ℝ × ℝ => ranadaChargeDensity c t s) =
      fun s : ℝ × ℝ × ℝ =>
        ranadaChargeSign c * batemanChargeDensity c 1 1 (-t) s / (4 * Real.pi ^ 2) :=
    funext fun s => ranadaChargeDensity_eq c t s
  rw [hfun]
  simp only [mul_div_assoc, integral_const_mul]
  have hint : (∫ s : ℝ × ℝ × ℝ, batemanChargeDensity c 1 1 (-t) s / (4 * Real.pi ^ 2)) =
      batemanCharge c 1 1 (-t) / (4 * Real.pi ^ 2) := by
    unfold batemanCharge
    simp only [div_eq_inv_mul, integral_const_mul]
  rw [hint, h.2]

/-- Each charge of the Hopf field is conserved. -/
theorem ranadaCharge_conserved (c : BatemanChargeKind) (t : ℝ) :
    ranadaCharge c t = ranadaCharge c 0 := by
  rw [ranadaCharge_eq, ranadaCharge_eq]

/-! ### The values of Table 1 -/

/-- The numerator of the Table 1 value of a charge in units of half the energy. -/
def tableOneNumerator (c : BatemanChargeKind) : ℤ :=
  match c with
  | .momentum i | .conformalSpace i => if i = 2 then 1 else 0
  | .angularMomentum i => if i = 2 then -1 else 0
  | .boost _ | .dilation => 0
  | .conformalTime => 2

/-- The value listed in Table 1 for a charge: the charge divided by the energy. -/
def tableOneCharge (c : BatemanChargeKind) : ℝ := (tableOneNumerator c : ℝ) / 2

/-- The Table 1 value of each charge is the published normalized charge of the
unit-power Bateman field up to the duality sign. -/
private theorem tableOneCharge_eq (c : BatemanChargeKind) :
    tableOneCharge c = ranadaChargeSign c * batemanNormalizedCharge c 1 1 := by
  cases c with
  | momentum i =>
      fin_cases i <;>
        norm_num [tableOneCharge, tableOneNumerator, ranadaChargeSign, batemanNormalizedCharge]
  | angularMomentum i =>
      fin_cases i <;>
        norm_num [tableOneCharge, tableOneNumerator, ranadaChargeSign, batemanNormalizedCharge]
  | boost i =>
      fin_cases i <;>
        simp [tableOneCharge, tableOneNumerator, ranadaChargeSign, batemanNormalizedCharge]
  | dilation =>
      simp [tableOneCharge, tableOneNumerator, ranadaChargeSign, batemanNormalizedCharge]
  | conformalTime =>
      simp [tableOneCharge, tableOneNumerator, ranadaChargeSign, batemanNormalizedCharge]
  | conformalSpace i =>
      fin_cases i <;>
        norm_num [tableOneCharge, tableOneNumerator, ranadaChargeSign, batemanNormalizedCharge]

/-- At every real time, each conserved stress-energy charge component
divided by the energy takes the value listed in Table 1. -/
theorem ranadaCharge_div_energy (c : BatemanChargeKind) (t : ℝ) :
    ranadaCharge c t / ranadaEnergy t = tableOneCharge c := by
  have hp : (0 : ℕ) < 1 := by decide
  have hn : batemanCharge c 1 1 0 / batemanEnergy 1 1 0 = batemanNormalizedCharge c 1 1 :=
    batemanCharge_div_energy c hp hp 0
  rw [(integrable_and_conserved_batemanEnergy 1 1 0).2] at hn
  have hq : (0 : ℕ) < 1 := by decide
  have hE : batemanInitialEnergy 1 1 ≠ 0 := (batemanInitialEnergy_pos hp hq).ne'
  have hk : (4 : ℝ) * Real.pi ^ 2 ≠ 0 := by positivity
  have hB : batemanCharge c 1 1 0 =
      batemanNormalizedCharge c 1 1 * batemanInitialEnergy 1 1 := (div_eq_iff hE).mp hn
  rw [ranadaCharge_eq, ranadaEnergy_eq, tableOneCharge_eq, hB]
  field_simp [hE, hk]

/-- Each charge of the Hopf field is the Table 1 fraction of its energy. -/
theorem ranadaCharge_eq_energy_mul (c : BatemanChargeKind) (t : ℝ) :
    ranadaCharge c t = tableOneCharge c * ranadaEnergy t := by
  rw [← ranadaCharge_div_energy, div_mul_cancel₀ _ (ranadaEnergy_ne_zero t)]

/-- Every conserved stress-energy charge component of the Hopf field
is an integer multiple of half the total energy. -/
theorem ranadaCharge_eq_half_multiple (c : BatemanChargeKind) (t : ℝ) :
    ranadaCharge c t = (tableOneNumerator c : ℝ) * (ranadaEnergy t / 2) := by
  rw [ranadaCharge_eq_energy_mul]
  unfold tableOneCharge
  ring

/-- The axial momentum is half the energy. -/
theorem ranadaMomentum_two (t : ℝ) : ranadaCharge (.momentum 2) t = ranadaEnergy t / 2 := by
  rw [ranadaCharge_eq_energy_mul]
  have h : tableOneCharge (.momentum 2) = 1 / 2 := by
    norm_num [tableOneCharge, tableOneNumerator]
  rw [h]
  ring

/-- The first transverse momentum component vanishes. -/
theorem ranadaMomentum_zero (t : ℝ) : ranadaCharge (.momentum 0) t = 0 := by
  rw [ranadaCharge_eq_energy_mul]
  simp [tableOneCharge, tableOneNumerator]

/-- The second transverse momentum component vanishes. -/
theorem ranadaMomentum_one (t : ℝ) : ranadaCharge (.momentum 1) t = 0 := by
  rw [ranadaCharge_eq_energy_mul]
  simp [tableOneCharge, tableOneNumerator]

/-- The angular momentum along the propagation axis is minus half the energy. -/
theorem ranadaAngularMomentum_two (t : ℝ) :
    ranadaCharge (.angularMomentum 2) t = -(ranadaEnergy t / 2) := by
  rw [ranadaCharge_eq_energy_mul]
  have h : tableOneCharge (.angularMomentum 2) = -(1 / 2) := by
    norm_num [tableOneCharge, tableOneNumerator]
  rw [h]
  ring

/-- The first transverse angular momentum component vanishes. -/
theorem ranadaAngularMomentum_zero (t : ℝ) : ranadaCharge (.angularMomentum 0) t = 0 := by
  rw [ranadaCharge_eq_energy_mul]
  simp [tableOneCharge, tableOneNumerator]

/-- The second transverse angular momentum component vanishes. -/
theorem ranadaAngularMomentum_one (t : ℝ) : ranadaCharge (.angularMomentum 1) t = 0 := by
  rw [ranadaCharge_eq_energy_mul]
  simp [tableOneCharge, tableOneNumerator]

/-- Every boost component vanishes. -/
theorem ranadaBoost_eq_zero (i : Fin 3) (t : ℝ) : ranadaCharge (.boost i) t = 0 := by
  rw [ranadaCharge_eq_energy_mul]
  simp [tableOneCharge, tableOneNumerator]

/-- The dilation charge vanishes. -/
theorem ranadaDilation_eq_zero (t : ℝ) : ranadaCharge .dilation t = 0 := by
  rw [ranadaCharge_eq_energy_mul]
  simp [tableOneCharge, tableOneNumerator]

/-- The time special conformal charge equals the energy. -/
theorem ranadaConformalTime_eq_energy (t : ℝ) :
    ranadaCharge .conformalTime t = ranadaEnergy t := by
  rw [ranadaCharge_eq_energy_mul]
  simp [tableOneCharge, tableOneNumerator]

/-- The axial spatial special conformal charge is half the energy. -/
theorem ranadaConformalSpace_two (t : ℝ) :
    ranadaCharge (.conformalSpace 2) t = ranadaEnergy t / 2 := by
  rw [ranadaCharge_eq_energy_mul]
  have h : tableOneCharge (.conformalSpace 2) = 1 / 2 := by
    norm_num [tableOneCharge, tableOneNumerator]
  rw [h]
  ring

/-- The transverse spatial special conformal charges vanish. -/
theorem ranadaConformalSpace_zero (i : Fin 3) (h : i ≠ 2) (t : ℝ) :
    ranadaCharge (.conformalSpace i) t = 0 := by
  rw [ranadaCharge_eq_energy_mul]
  have hn : tableOneNumerator (.conformalSpace i) = 0 := by
    simp [tableOneNumerator, h]
  unfold tableOneCharge
  rw [hn]
  simp

/-- The momentum vector of the Hopf field. -/
noncomputable def ranadaMomentum (t : ℝ) : Fin 3 → ℝ :=
  fun i => ranadaCharge (.momentum i) t

/-- The total four-momentum is timelike: the squared energy exceeds the squared
momentum by three quarters of the squared energy. -/
theorem ranadaEnergy_sq_sub_momentum_sq (t : ℝ) :
    ranadaEnergy t ^ 2 - squaredLength (ranadaMomentum t) = (3 / 4) * ranadaEnergy t ^ 2 := by
  have hs : squaredLength (ranadaMomentum t) =
      ranadaCharge (.momentum 0) t * ranadaCharge (.momentum 0) t +
      ranadaCharge (.momentum 1) t * ranadaCharge (.momentum 1) t +
      ranadaCharge (.momentum 2) t * ranadaCharge (.momentum 2) t := rfl
  rw [hs, ranadaMomentum_zero, ranadaMomentum_one, ranadaMomentum_two]
  ring

/-- The total four-momentum of the Hopf field satisfies the timelike
inequality giving the rest-frame criterion. -/
theorem ranadaEnergy_sq_sub_momentum_sq_pos (t : ℝ) :
    0 < ranadaEnergy t ^ 2 - squaredLength (ranadaMomentum t) := by
  rw [ranadaEnergy_sq_sub_momentum_sq]
  exact mul_pos (by norm_num) (sq_pos_of_pos (ranadaEnergy_pos t))

/-! ### The special conformal densities as printed -/

/-- The special conformal current density as printed in Table 1,
`(x² + t²)E + t P·x`, with `E` the energy density and `P` the momentum
density of the Hopf field. -/
noncomputable def printedConformalTimeDensity (t : ℝ) (s : ℝ × ℝ × ℝ) : ℝ :=
  (squaredLength (batemanCartesianCoordinates s) + t ^ 2) * ranadaEnergyDensity t s +
    t * dot3 (batemanCartesianCoordinates s) (ranadaPoynting t s)

/-- The spatial special conformal charge density as printed in Table 1,
`2x(P·x) − 2tEx − x²P`. -/
noncomputable def printedConformalSpaceDensity (i : Fin 3) (t : ℝ) (s : ℝ × ℝ × ℝ) : ℝ :=
  2 * batemanCartesianCoordinates s i * dot3 (batemanCartesianCoordinates s) (ranadaPoynting t s) -
    2 * t * ranadaEnergyDensity t s * batemanCartesianCoordinates s i -
    squaredLength (batemanCartesianCoordinates s) * ranadaPoynting t s i

/-- The printed current density exceeds the conserved one by `3t P·x`. -/
theorem printedConformalTimeDensity_eq (t : ℝ) (s : ℝ × ℝ × ℝ) :
    printedConformalTimeDensity t s =
      ranadaChargeDensity .conformalTime t s +
        3 * t * dot3 (batemanCartesianCoordinates s) (ranadaPoynting t s) := by
  unfold printedConformalTimeDensity ranadaChargeDensity
  simp only [maxwellChargeDensity]
  ring

/-- The printed charge density is the conserved one without its `t²P` term. -/
theorem printedConformalSpaceDensity_eq (i : Fin 3) (t : ℝ) (s : ℝ × ℝ × ℝ) :
    printedConformalSpaceDensity i t s =
      ranadaChargeDensity (.conformalSpace i) t s - t ^ 2 * ranadaPoynting t s i := by
  unfold printedConformalSpaceDensity ranadaChargeDensity
  simp only [maxwellChargeDensity]
  ring

/-- The mixed moment of the Poynting vector is integrable on every time slice. -/
theorem integrable_dot3_position_poynting (t : ℝ) :
    Integrable (fun s : ℝ × ℝ × ℝ =>
      dot3 (batemanCartesianCoordinates s) (ranadaPoynting t s)) := by
  have h : (fun s : ℝ × ℝ × ℝ => dot3 (batemanCartesianCoordinates s) (ranadaPoynting t s)) =
      fun s : ℝ × ℝ × ℝ =>
        (dot3 (batemanCartesianCoordinates s) (ranadaPoynting t s) - t * ranadaEnergyDensity t s) +
          t * ranadaEnergyDensity t s := by
    funext s
    ring
  rw [h]
  exact (integrable_ranadaChargeDensity .dilation t).add
    ((integrable_ranadaEnergyDensity t).const_mul t)

/-- The mixed moment of the Poynting vector equals the time multiplied by the
energy: this is the vanishing of the dilation charge. -/
theorem integral_dot3_position_poynting (t : ℝ) :
    (∫ s : ℝ × ℝ × ℝ, dot3 (batemanCartesianCoordinates s) (ranadaPoynting t s)) =
      t * ranadaEnergy t := by
  have hd : (∫ s : ℝ × ℝ × ℝ, ranadaChargeDensity .dilation t s) = 0 := by
    have h := ranadaDilation_eq_zero t
    unfold ranadaCharge at h
    exact h
  have hdef : (fun s : ℝ × ℝ × ℝ => ranadaChargeDensity .dilation t s) =
      fun s : ℝ × ℝ × ℝ =>
        dot3 (batemanCartesianCoordinates s) (ranadaPoynting t s) - t * ranadaEnergyDensity t s :=
    funext fun s => rfl
  have hsub : (∫ s : ℝ × ℝ × ℝ, ranadaChargeDensity .dilation t s) =
      (∫ s : ℝ × ℝ × ℝ, dot3 (batemanCartesianCoordinates s) (ranadaPoynting t s)) -
        t * ranadaEnergy t := by
    rw [hdef]
    rw [integral_sub (integrable_dot3_position_poynting t)
      ((integrable_ranadaEnergyDensity t).const_mul t)]
    simp only [integral_const_mul]
    unfold ranadaEnergy
    rfl
  rw [hd] at hsub
  linarith

/-- The printed current density is integrable on every time slice. -/
theorem integrable_printedConformalTimeDensity (t : ℝ) :
    Integrable (printedConformalTimeDensity t) := by
  have h : printedConformalTimeDensity t =
      fun s : ℝ × ℝ × ℝ =>
        ranadaChargeDensity .conformalTime t s +
          3 * t * dot3 (batemanCartesianCoordinates s) (ranadaPoynting t s) :=
    funext fun s => printedConformalTimeDensity_eq t s
  rw [h]
  exact (integrable_ranadaChargeDensity .conformalTime t).add
    ((integrable_dot3_position_poynting t).const_mul (3 * t))

/-- The printed time component integrates to the conserved charge plus
`3t²` times the energy. Dividing by the energy gives the listed value `1`
exactly at time zero. -/
theorem integral_printedConformalTimeDensity (t : ℝ) :
    (∫ s : ℝ × ℝ × ℝ, printedConformalTimeDensity t s) = (1 + 3 * t ^ 2) * ranadaEnergy t := by
  have h : (fun s : ℝ × ℝ × ℝ => printedConformalTimeDensity t s) =
      fun s : ℝ × ℝ × ℝ =>
        ranadaChargeDensity .conformalTime t s +
          3 * t * dot3 (batemanCartesianCoordinates s) (ranadaPoynting t s) :=
    funext fun s => printedConformalTimeDensity_eq t s
  rw [h, integral_add (integrable_ranadaChargeDensity .conformalTime t)
    ((integrable_dot3_position_poynting t).const_mul (3 * t))]
  simp only [integral_const_mul]
  rw [integral_dot3_position_poynting]
  change ranadaCharge .conformalTime t + 3 * t * (t * ranadaEnergy t) = _
  rw [ranadaConformalTime_eq_energy]
  ring

/-- The printed charge density is integrable on every time slice. -/
theorem integrable_printedConformalSpaceDensity (i : Fin 3) (t : ℝ) :
    Integrable (printedConformalSpaceDensity i t) := by
  have h : printedConformalSpaceDensity i t =
      fun s : ℝ × ℝ × ℝ =>
        ranadaChargeDensity (.conformalSpace i) t s - t ^ 2 * ranadaPoynting t s i :=
    funext fun s => printedConformalSpaceDensity_eq i t s
  rw [h]
  exact (integrable_ranadaChargeDensity (.conformalSpace i) t).sub
    ((integrable_ranadaPoynting t i).const_mul (t ^ 2))

/-- The integral of each printed spatial component is the conserved charge
component minus `t²` times the momentum component. -/
theorem integral_printedConformalSpaceDensity (i : Fin 3) (t : ℝ) :
    (∫ s : ℝ × ℝ × ℝ, printedConformalSpaceDensity i t s) =
      (tableOneCharge (.conformalSpace i) - t ^ 2 * tableOneCharge (.momentum i)) *
        ranadaEnergy t := by
  have h : (fun s : ℝ × ℝ × ℝ => printedConformalSpaceDensity i t s) =
      fun s : ℝ × ℝ × ℝ =>
        ranadaChargeDensity (.conformalSpace i) t s - t ^ 2 * ranadaPoynting t s i :=
    funext fun s => printedConformalSpaceDensity_eq i t s
  rw [h, integral_sub (integrable_ranadaChargeDensity (.conformalSpace i) t)
    ((integrable_ranadaPoynting t i).const_mul (t ^ 2))]
  simp only [integral_const_mul]
  change ranadaCharge (.conformalSpace i) t - t ^ 2 * ranadaCharge (.momentum i) t = _
  rw [ranadaCharge_eq_energy_mul, ranadaCharge_eq_energy_mul]
  ring

/-- The axial printed charge density integrates to `(1 − t²)/2` times the
energy. -/
theorem integral_printedConformalSpaceDensity_two (t : ℝ) :
    (∫ s : ℝ × ℝ × ℝ, printedConformalSpaceDensity 2 t s) =
      (1 - t ^ 2) * (ranadaEnergy t / 2) := by
  rw [integral_printedConformalSpaceDensity]
  have h1 : tableOneCharge (.conformalSpace 2) = 1 / 2 := by
    norm_num [tableOneCharge, tableOneNumerator]
  have h2 : tableOneCharge (.momentum 2) = 1 / 2 := by
    norm_num [tableOneCharge, tableOneNumerator]
  rw [h1, h2]
  ring

/-- The transverse printed charge densities integrate to zero. -/
theorem integral_printedConformalSpaceDensity_zero (i : Fin 3) (h : i ≠ 2) (t : ℝ) :
    (∫ s : ℝ × ℝ × ℝ, printedConformalSpaceDensity i t s) = 0 := by
  rw [integral_printedConformalSpaceDensity]
  have h1 : tableOneNumerator (.conformalSpace i) = 0 := by simp [tableOneNumerator, h]
  have h2 : tableOneNumerator (.momentum i) = 0 := by simp [tableOneNumerator, h]
  unfold tableOneCharge
  rw [h1, h2]
  simp

/-- At time zero the printed current density integrates to the energy. -/
theorem integral_printedConformalTimeDensity_zero :
    (∫ s : ℝ × ℝ × ℝ, printedConformalTimeDensity 0 s) = ranadaEnergy 0 := by
  rw [integral_printedConformalTimeDensity]
  norm_num

/-- At time zero the printed charge densities integrate to the conserved
charges. -/
theorem integral_printedConformalSpaceDensity_zero_time (i : Fin 3) :
    (∫ s : ℝ × ℝ × ℝ, printedConformalSpaceDensity i 0 s) =
      ranadaCharge (.conformalSpace i) 0 := by
  rw [integral_printedConformalSpaceDensity]
  have h1 : tableOneCharge (.conformalSpace i) - (0 : ℝ) ^ 2 * tableOneCharge (.momentum i) =
      tableOneCharge (.conformalSpace i) := by ring
  rw [h1]
  exact (ranadaCharge_eq_energy_mul (.conformalSpace i) 0).symm

end Qatlib.Papers.KnottedLight08.ConformalCharge
