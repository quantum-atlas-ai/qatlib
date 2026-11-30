/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.KnottedLight08.ConformalCharge.TableOneCharges

/-!
# Table 1 charge consumers

Concrete times check the conserved charges of the Hopf field against the
values printed in Table 1 of the paper, the timelike total four-momentum,
the charge components in units of half the energy, and the integrals of the two
special conformal densities as printed.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open Qatlib.Papers.KnottedLight08.ConformalCharge
open Qatlib.Papers.KnottedLight08.HopfField (squaredLength)
open Qatlib.Papers.KnotLight13.TorusFamily (BatemanChargeKind)

/-- The energy is positive at a concrete late time. -/
example : 0 < ranadaEnergy 7 :=
  ranadaEnergy_pos 7

/-- The energy does not change between `t = -2` and `t = 0`. -/
example : ranadaEnergy (-2) = ranadaEnergy 0 := by
  rw [ranadaEnergy_eq, ranadaEnergy_eq]

/-- The axial momentum is half the energy at `t = 1`. -/
example : ranadaCharge (.momentum 2) 1 = ranadaEnergy 1 / 2 :=
  ranadaMomentum_two 1

/-- The first transverse momentum component vanishes at `t = -3`. -/
example : ranadaCharge (.momentum 0) (-3) = 0 :=
  ranadaMomentum_zero (-3)

/-- The second transverse momentum component vanishes at `t = 5`. -/
example : ranadaCharge (.momentum 1) 5 = 0 :=
  ranadaMomentum_one 5

/-- The axial angular momentum is minus half the energy at `t = 2`. -/
example : ranadaCharge (.angularMomentum 2) 2 = -(ranadaEnergy 2 / 2) :=
  ranadaAngularMomentum_two 2

/-- The transverse angular momentum components vanish at `t = 2`. -/
example : ranadaCharge (.angularMomentum 0) 2 = 0 ∧ ranadaCharge (.angularMomentum 1) 2 = 0 :=
  ⟨ranadaAngularMomentum_zero 2, ranadaAngularMomentum_one 2⟩

/-- Every boost component vanishes at `t = 3`. -/
example (i : Fin 3) : ranadaCharge (.boost i) 3 = 0 :=
  ranadaBoost_eq_zero i 3

/-- The dilation charge vanishes at `t = -1`. -/
example : ranadaCharge .dilation (-1) = 0 :=
  ranadaDilation_eq_zero (-1)

/-- The time special conformal charge equals the energy at `t = 1/2`. -/
example : ranadaCharge .conformalTime (1 / 2) = ranadaEnergy (1 / 2) :=
  ranadaConformalTime_eq_energy (1 / 2)

/-- The axial spatial special conformal charge is half the energy at `t = 0`. -/
example : ranadaCharge (.conformalSpace 2) 0 = ranadaEnergy 0 / 2 :=
  ranadaConformalSpace_two 0

/-- The transverse spatial special conformal charges vanish at `t = 4`. -/
example :
    ranadaCharge (.conformalSpace 0) 4 = 0 ∧ ranadaCharge (.conformalSpace 1) 4 = 0 :=
  ⟨ranadaConformalSpace_zero 0 (by decide) 4, ranadaConformalSpace_zero 1 (by decide) 4⟩

/-- Each charge is conserved between `t = 0` and `t = 11`. -/
example (c : BatemanChargeKind) : ranadaCharge c 11 = ranadaCharge c 0 :=
  ranadaCharge_conserved c 11

/-- The axial momentum divided by the energy is `1/2` at `t = 9`. -/
example : ranadaCharge (.momentum 2) 9 / ranadaEnergy 9 = 1 / 2 := by
  rw [ranadaCharge_div_energy]
  norm_num [tableOneCharge, tableOneNumerator]

/-- The axial angular momentum divided by the energy is `-1/2` at `t = 9`. -/
example : ranadaCharge (.angularMomentum 2) 9 / ranadaEnergy 9 = -(1 / 2) := by
  rw [ranadaCharge_div_energy]
  norm_num [tableOneCharge, tableOneNumerator]

/-- The time special conformal charge divided by the energy is `1` at `t = 9`. -/
example : ranadaCharge .conformalTime 9 / ranadaEnergy 9 = 1 := by
  rw [ranadaCharge_div_energy]
  norm_num [tableOneCharge, tableOneNumerator]

/-- The axial spatial special conformal charge divided by the energy is `1/2`
at `t = 9`. -/
example : ranadaCharge (.conformalSpace 2) 9 / ranadaEnergy 9 = 1 / 2 := by
  rw [ranadaCharge_div_energy]
  norm_num [tableOneCharge, tableOneNumerator]

/-- A boost component divided by the energy is `0` at `t = 9`. -/
example : ranadaCharge (.boost 0) 9 / ranadaEnergy 9 = 0 := by
  rw [ranadaCharge_div_energy]
  norm_num [tableOneCharge, tableOneNumerator]

/-- Every charge is an integer multiple of half the energy. -/
example (c : BatemanChargeKind) (t : ℝ) :
    ∃ n : ℤ, ranadaCharge c t = (n : ℝ) * (ranadaEnergy t / 2) :=
  ⟨tableOneNumerator c, ranadaCharge_eq_half_multiple c t⟩

/-- The axial component of the momentum vector is half the energy at `t = 1`. -/
example : ranadaMomentum 1 2 = ranadaEnergy 1 / 2 :=
  ranadaMomentum_two 1

/-- The transverse components of the momentum vector vanish at `t = 1`. -/
example : ranadaMomentum 1 0 = 0 ∧ ranadaMomentum 1 1 = 0 :=
  ⟨ranadaMomentum_zero 1, ranadaMomentum_one 1⟩

/-- The squared energy exceeds the squared momentum by three quarters of the
squared energy at `t = 1`. -/
example :
    ranadaEnergy 1 ^ 2 - squaredLength (ranadaMomentum 1) = (3 / 4) * ranadaEnergy 1 ^ 2 :=
  ranadaEnergy_sq_sub_momentum_sq 1

/-- The total momentum is timelike at `t = 1`. -/
example : 0 < ranadaEnergy 1 ^ 2 - squaredLength (ranadaMomentum 1) :=
  ranadaEnergy_sq_sub_momentum_sq_pos 1

/-- The printed current density integrates to `4` times the energy at `t = 1`:
it equals the conserved charge only at time zero. -/
example : (∫ s : ℝ × ℝ × ℝ, printedConformalTimeDensity 1 s) = 4 * ranadaEnergy 1 := by
  rw [integral_printedConformalTimeDensity]
  norm_num

/-- The printed current density integrates to the energy at `t = 0`. -/
example : (∫ s : ℝ × ℝ × ℝ, printedConformalTimeDensity 0 s) = ranadaEnergy 0 :=
  integral_printedConformalTimeDensity_zero

/-- The printed current density is the conserved one at time zero. -/
example (s : ℝ × ℝ × ℝ) :
    printedConformalTimeDensity 0 s = ranadaChargeDensity .conformalTime 0 s := by
  rw [printedConformalTimeDensity_eq]
  ring

/-- The printed axial charge density integrates to zero at `t = 1`. -/
example : (∫ s : ℝ × ℝ × ℝ, printedConformalSpaceDensity 2 1 s) = 0 := by
  rw [integral_printedConformalSpaceDensity_two]
  ring

/-- The printed transverse charge densities integrate to zero at `t = 1`. -/
example : (∫ s : ℝ × ℝ × ℝ, printedConformalSpaceDensity 0 1 s) = 0 :=
  integral_printedConformalSpaceDensity_zero 0 (by decide) 1

/-- The printed axial charge density integrates to the conserved charge at
`t = 0`. -/
example :
    (∫ s : ℝ × ℝ × ℝ, printedConformalSpaceDensity 2 0 s) = ranadaEnergy 0 / 2 := by
  rw [integral_printedConformalSpaceDensity_zero_time, ranadaConformalSpace_two]

/-- The printed axial charge density is the conserved one at time zero. -/
example (s : ℝ × ℝ × ℝ) :
    printedConformalSpaceDensity 2 0 s = ranadaChargeDensity (.conformalSpace 2) 0 s := by
  rw [printedConformalSpaceDensity_eq]
  ring

/-- The printed densities are integrable on every time slice. -/
example (t : ℝ) :
    Integrable (printedConformalTimeDensity t) ∧
      Integrable (printedConformalSpaceDensity 2 t) :=
  ⟨integrable_printedConformalTimeDensity t, integrable_printedConformalSpaceDensity 2 t⟩

#print axioms ranadaCharge_div_energy
#print axioms ranadaCharge_conserved
#print axioms ranadaEnergy_pos
#print axioms ranadaCharge_eq_half_multiple
#print axioms ranadaEnergy_sq_sub_momentum_sq_pos
#print axioms integral_printedConformalTimeDensity
#print axioms integral_printedConformalSpaceDensity_two
