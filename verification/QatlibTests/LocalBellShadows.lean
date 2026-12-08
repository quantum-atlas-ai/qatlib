/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.LocalBellSh24.DimerHits

namespace QatlibTests.LocalBellShadows

open scoped BigOperators
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.HHLManyBody22.HomOverlap
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Papers.LocalBellSh24.DimerHits

/-- The cross-axis letter is hit by one third of the six relative settings. -/
public theorem cross_axis_hit : hitMass (some 1, some 0) = 1 / 3 :=
  dimer_hit_mass (some 1) (some 0)

/-- Splitting a single dimer makes the finite readout blind to that word. -/
public theorem split_dimer_missed :
    coveringHitMass (fun _ : Fin 1 => (none, some 0)) = 0 :=
  covering_hit_mass_eq_zero _ 0 (by decide)

/-- A site pair need not be copies of the same state for the Y sign operator
to follow from the canonical Bell circuit. -/
public theorem physical_y_dimer (x y : Bool × Bool) :
    ((∑ z, homBell z x * Qatlib.Papers.ExpLearnHuang21.bellPauliSign .Y z * homBell z y : ℝ) : ℂ) =
      pauli1Matrix .Y (boolEquivFin2 x.1) (boolEquivFin2 y.1) *
      pauli1Matrix .Y (boolEquivFin2 x.2) (boolEquivFin2 y.2) :=
  canonical_dimer_pullback .Y x y

/-- When exp(delta) = 3/2, the half-density Eq. (16) value is strictly
larger than the eight-site Pauli benchmark. -/
public theorem half_density_example :
    (81 : ℝ) < (((3 - 2 * (1/2 : ℝ)) / 9) * ((1/2 : ℝ) / 3) ^ 2)⁻¹ :=
  half_density_eight_site_no_gain (1/2) (by norm_num) (by norm_num)

end QatlibTests.LocalBellShadows
