/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuatLift26.Gauge.CoulombNormalization

/-!
# Clebsch gauge consumer

The winding fields have nonzero physical velocity. The seed with two
equal-modulus complex components exercises the tie convention with
distinct, nonreal components.
-/

open scoped Quaternion ContDiff BigOperators
open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open Qatlib.Concepts.EffectiveGauge.RationalFlow
open Qatlib.Concepts.EffectiveGauge.TorusFourier
open Qatlib.Papers.QuatLift26.Gauge

set_option warningAsError true

noncomputable section

private def seed : ℍ := ⟨1/2, 1/2, 1/2, -1/2⟩
private def rotatedSeed : ℍ := iAxis * seed
private def winding : Fin 3 → ℤ := fun _ => 1

/-- The tie-case seed has unit Euclidean norm. -/
private theorem seed_unit : ‖seed‖ = 1 := by
  apply (normSq_eq_one_iff _).mp
  norm_num [seed, Quaternion.normSq_def']

/-- Left rotation by the imaginary unit preserves the unit norm of the seed. -/
private theorem rotated_unit : ‖rotatedSeed‖ = 1 := by
  simp [rotatedSeed, norm_mul, seed_unit]

/-- The two seeds differ by a left quarter turn and have the same spin. -/
private theorem rotated_spin : hopf rotatedSeed = hopf seed := by
  have h : phase (Real.pi / 2) = iAxis := by
    simp [phase]
  rw [rotatedSeed, ← h]
  exact hopf_phase _ _

private def sourceSpin : SpatialPoint → SpatialPoint :=
  fun _ => WithLp.toLp 2 ![(hopf seed).imI, (hopf seed).imJ, (hopf seed).imK]

example : maxComponent seed = (⟨1/2, 1/2⟩ : ℂ) := by
  norm_num [maxComponent, seed, Complex.normSq_apply]

example : ∃! c : ℍ, ‖c‖ = 1 ∧ c.imJ = 0 ∧ c.imK = 0 ∧
    HasPositiveMaxComponent (c * seed) :=
  exists_unique_positive_max_component seed seed_unit

example : velocity 2 (windingLift winding seed) 0 0 = 2 := by
  rw [windingLift_velocity _ _ seed_unit]
  norm_num [winding]

example : ∃ θ : ℝ, ∀ x,
    windingLift winding rotatedSeed x = phase θ * windingLift winding seed x := by
  apply same_velocity_constant_phase 2 (by norm_num) _ _
    (contDiff_windingLift _ _) (contDiff_windingLift _ _)
    (windingLift_norm _ _ seed_unit) (windingLift_norm _ _ rotated_unit)
  · intro x
    rw [windingLift_hopf, windingLift_hopf, rotated_spin]
  · funext x
    ext j
    rw [windingLift_velocity _ _ rotated_unit, windingLift_velocity _ _ seed_unit]

example :
    let q := windingLift winding seed
    ∃! r : QuaternionField, ContDiff ℝ ∞ r ∧ (∀ x, ‖r x‖ = 1) ∧
      IsPeriodicField r ∧ IsSolenoidal r ∧ (∀ x, hopf (r x) = hopf (q x)) ∧
      velocity 2 r = velocity 2 q ∧ HasPositiveMaxComponent (r 0) :=
  exists_unique_velocity_fixed_lift 2 (by norm_num) _ (contDiff_windingLift _ _)
    (windingLift_norm _ _ seed_unit) (windingLift_periodic _ _) (windingLift_solenoidal _ _ seed_unit) 0

example :
    ∃! r : QuaternionField, ContDiff ℝ ∞ r ∧ (∀ x, ‖r x‖ = 1) ∧
      IsPeriodicField r ∧ IsSolenoidal r ∧ (∀ x, hopf (r x) = spinOfVector (sourceSpin x)) ∧
      (∀ j, physicalCubeMean (fun x => connection r x j) =
        physicalCubeMean (fun x => connection (windingLift winding seed) x j)) ∧
      HasPositiveMaxComponent (r 0) := by
  apply exists_unique_mean_fixed_lift sourceSpin contDiff_const _
    (contDiff_windingLift _ _) (windingLift_norm _ _ seed_unit) (windingLift_periodic _ _) _ 0
  intro x
  rw [windingLift_hopf]
  ext <;> simp [sourceSpin, spinOfVector, hopf_re]

example :
    let θ : SpatialPoint → ℝ := fun x => (windingLinear winding x)^2
    let q := windingLift winding seed
    divergence (velocity 1 (fun x => phase (θ x) * q x)) 0 =
      ∑ j : Fin 3, spatialWordPartial θ [j, j] 0 := by
  have h := (left_phase_divergence _ _ (contDiff_windingLift winding seed)
    ((windingLinear winding).contDiff.pow 2) (windingLift_norm _ _ seed_unit)).2 0
  rwa [windingLift_solenoidal winding seed seed_unit 0, zero_add] at h

example :
    ∑ j : Fin 3, (star (spatialWordPartial (windingLift winding seed) [j, j] 0) *
      iAxis * windingLift winding seed 0).re = 0 := by
  have h := divergence_velocity_eq_quaternion_laplacian 1 (windingLift winding seed)
    (contDiff_windingLift _ _) 0
  rw [windingLift_solenoidal winding seed seed_unit 0, one_mul] at h
  exact h.symm

#print axioms exists_unique_positive_max_component
#print axioms same_velocity_constant_phase
#print axioms exists_unique_velocity_fixed_lift
#print axioms divergence_velocity_eq_quaternion_laplacian
#print axioms left_phase_divergence
#print axioms exists_unique_mean_fixed_lift
