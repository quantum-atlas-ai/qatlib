/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.KnottedLight08.NullLinking.ZeroFiberPairLinking

/-!
# Compactified zero-fiber consumers

The initial physical axes and pole circles distinguish the actual zero
fibers from their images in the Gauss chart. The winding checks use
nonzero complex labels at nonzero positive and negative times.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.KnottedLight08.NullLinking
open Qatlib.Papers.KnottedLight08.NullLinking
open Qatlib.Papers.KnotLight13.TorusFamily (batemanRay_zero)
open Complex (I)

local notation "Space" => ℝ × ℝ × ℝ

example :
    (OnePoint.infty : OnePoint Space) ∈
      compactifiedFiber (magneticFiberAt 0 0) :=
  (mem_compactified_magnetic_zero_iff 0 _).mpr (by rw [magneticHopfChart_infty])

example : ((↑((0, 1, 0) : Space)) : OnePoint Space) ∉
    compactifiedFiber (magneticFiberAt 0 0) := by
  rw [compactified_magnetic_zero_fiber, magnetic_zero_fiber_eq_reflected_axis]
  simp [OnePoint.coe_ne_infty, OnePoint.coe_injective.eq_iff, batemanRay_zero]

example : ((↑((1, 0, 0) : Space)) : OnePoint Space) ∉
    compactifiedFiber (electricFiberAt 0 0) := by
  rw [mem_compactified_electric_fiber_iff]
  rw [Homeomorph.onePointCongr_apply, OnePoint.map_some]
  change (↑(electricToMagnetic (1, 0, 0)) : OnePoint Space) ∉
    compactifiedFiber (magneticFiberAt 0 (-I * 0))
  have hturn : electricToMagnetic (1, 0, 0) = (0, 1, 0) := by
    change ((-(0 : ℝ)), (1 : ℝ), (0 : ℝ)) = (0, 1, 0)
    simp
  rw [hturn, mul_zero, compactified_magnetic_zero_fiber, magnetic_zero_fiber_eq_reflected_axis]
  simp [OnePoint.coe_ne_infty, OnePoint.coe_injective.eq_iff, batemanRay_zero]

example :
    Set.range (compactifiedPhaseLoop (magneticHopfChart 1) OnePoint.infty) =
      compactifiedFiber (magneticFiberAt 1 0) := by
  apply range_magnetic_zero_phase
  rw [compactified_magnetic_zero_fiber]
  exact Set.mem_insert _ _

example :
    Set.range (compactifiedPhaseLoop (electricHopfChart (-1)) OnePoint.infty) =
      compactifiedFiber (electricFiberAt (-1) 0) := by
  apply range_electric_zero_phase
  rw [compactified_electric_zero_fiber]
  exact Set.mem_insert _ _

example : compactifiedZeroLinking (magneticHopfChart 1)
    (↑(magneticCircleAt 1 1 1 0) : OnePoint Space) = 1 := by
  have hd : (0 : ℝ) < 1 ^ 2 + 1 ^ 2 := by norm_num
  apply compactified_magnetic_zero_linking_eq_one 1 1 1 hd
  apply subset_closure
  refine ⟨_, ?_, rfl⟩
  rw [← range_magnetic_circle_at 1 1 1 hd]
  exact Set.mem_range_self 0

example : compactifiedZeroLinking (electricHopfChart (-1))
    (↑(electricCircleAt 1 2 (-1) 0) : OnePoint Space) = 1 := by
  have hd : (0 : ℝ) < 1 ^ 2 + 2 ^ 2 := by norm_num
  apply compactified_electric_zero_linking_eq_one 1 2 (-1) hd
  apply subset_closure
  refine ⟨_, ?_, rfl⟩
  rw [← range_electric_circle_at 1 2 (-1) hd]
  exact Set.mem_range_self 0

example :
    Set.MapsTo (zeroPairGaussChart (magneticHopfChart 1) 1)
      (compactifiedFiber (magneticFiberAt 1 0))
      (Set.range (fun θ => (↑(magneticPoleCircleAt 1 θ) : OnePoint Space))) := by
  intro x hx
  rw [← (gaussLinking_compactified_magnetic_zero_pair 1 1 1 (by norm_num)).2.1]
  exact ⟨x, hx, rfl⟩

example :
    Set.MapsTo (zeroPairGaussChart (electricHopfChart (-1)) (-1))
      (compactifiedFiber (electricFiberAt (-1) 0))
      (Set.range (fun θ => (↑(magneticPoleCircleAt (-1) θ) : OnePoint Space))) := by
  intro x hx
  rw [← (gaussLinking_compactified_electric_zero_pair 1 2 (-1) (by norm_num)).2.1]
  exact ⟨x, hx, rfl⟩

#print axioms magnetic_compactified_phase_orientation
#print axioms electric_compactified_phase_orientation
#print axioms compactified_magnetic_zero_linking_eq_one
#print axioms compactified_electric_zero_linking_eq_one
#print axioms zeroPairGaussChart_phase
#print axioms gaussLinking_compactified_magnetic_zero_pair
#print axioms gaussLinking_compactified_electric_zero_pair
