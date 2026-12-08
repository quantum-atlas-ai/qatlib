/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HydroSpinLatt21.GKModel.BesselModeSelection
import Mathlib.Tactic.NormNum

/-! # Rotation-mode and inertial energy regressions for the Bessel lattice -/

set_option autoImplicit false

noncomputable section

namespace QatlibTests

open Qatlib.Papers.HydroSpinLatt21.GKModel
open Qatlib.Papers.HydroSpinLatt21.GKModel

example : modeMinimum 2 1 true < modeMinimum 2 1 false :=
  (ferromagnetic_mode_iff 2 1).2 (by norm_num)

example : modeMinimum 2 (-1) false < modeMinimum 2 (-1) true :=
  (antiferromagnetic_mode_iff 2 (-1)).2 (by norm_num)

example : modeMinimum 2 0 true = modeMinimum 2 0 false :=
  (orbital_modes_tie_iff 2 0).2 (Or.inr rfl)

example : orbitalMeanPotential (-2) (-1) true Real.pi = modeMinimum (-2) (-1) true := by
  rw [orbital_mode_offset_iff]
  norm_num

private def centers : Fin 3 → ℝ := ![0, 1, 3]

private def links (i j : Fin 3) : ℝ := if i = j then 0 else 1

private theorem links_symmetric (i j : Fin 3) : links i j = links j i := by
  simp [links, eq_comm]

private def phase (t : ℝ) : ℝ := (1 / 2) * t + (3 / 16) * t ^ 2

private def speed (t : ℝ) : ℝ := 1 / 2 + (3 / 8) * t

example : 0 <
    deriv (fun t => besselLatticeEnergy 1 1 1 1 centers links (fun _ => phase t)
      (fun _ => speed t)) 0 := by
  have hφ : HasDerivAt phase (speed 0) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
    have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (3 / 16 : ℝ)
    refine (h1.fun_add h2).congr_deriv ?_
    norm_num [speed]
  have hω : HasDerivAt speed (3 / 8) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul (3 / 8 : ℝ))).congr_deriv ?_
    norm_num
  have htorque (i : Fin 3) : receivedTorque 1 1 1 centers links (fun _ => phase 0) i = 0 := by
    simp [receivedTorque, besselPairTorque, gk_pair_force_self_eq_zero]
  have h := bessel_lattice_rayleigh_balance 1 1 1 1 1 1 centers links links_symmetric
    (fun _ => phase) (fun _ => speed) (fun _ _ => 3 / 8) 0 (fun _ => hφ) (fun _ => hω)
    (fun i => by
      rw [htorque i]
      norm_num [rayleighAngularAcceleration, speed])
  rw [h.deriv]
  norm_num [latticeRayleighPower, speed, Fin.sum_univ_three]

end QatlibTests
