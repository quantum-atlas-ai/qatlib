/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceAtlas

/-!
# Periodic Coulomb atlas consumer

An equatorial spin belongs to both chart domains. Its chart seeds are distinct, and
an integer winding gives a lift with nonzero connection and the same spin.
-/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Quaternion ContDiff

namespace QatlibTests.HopfCoulombAtlasRegression

open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open Qatlib.Concepts.EffectiveGauge.RationalFlow
open Qatlib.Concepts.EffectiveGauge.HopfAtlas

private def equator : SpatialPoint → SpatialPoint := fun _ => EuclideanSpace.single 1 1
private def spin : ℍ := sourceQuaternion equator 0
private def seed : ℍ := exactChartSeed .north spin
private def reference : QuaternionField := fun _ => seed
private def winding : Fin 3 → ℤ := fun j => if j = 0 then 1 else 0

/-- The source is a unit vector in the second coordinate direction. -/
private theorem equator_unit (x : SpatialPoint) : ‖equator x‖ = 1 := by simp [equator]

/-- The equator has zero first spin coordinate and hence lies in both charts. -/
private theorem spin_imI : spin.imI = 0 := by
  simp [spin, sourceQuaternion, spinOfVector, equator]

/-- The equator belongs to the north chart with strict margin. -/
private theorem north_valid : SeedChartValid .north spin := by
  change -(1 / 2 : ℝ) < spin.imI
  rw [spin_imI]
  norm_num

/-- The equator belongs to the south chart with strict margin. -/
private theorem south_valid : SeedChartValid .south spin := by
  change spin.imI < (1 / 2 : ℝ)
  rw [spin_imI]
  norm_num

/-- The north seed is a unit quaternion over the equatorial spin. -/
private theorem seed_spec : ‖seed‖ = 1 ∧ hopf seed = spin := by
  have h := exactChartSeed_spec .north spin rfl ((spinOfVector_norm _).trans (equator_unit 0))
    north_valid
  exact ⟨h.1, h.2.1⟩

/-- The constant reference has zero physical connection everywhere. -/
private theorem reference_connection (x : SpatialPoint) (j : Fin 3) :
    connection reference x j = 0 := by
  change connection (fun _ => seed) x j = 0
  simp [connection, spatialPartial, connectionValue]

/-- The constant reference is a periodic Coulomb lift. -/
private theorem reference_lift : IsPeriodicCoulombLift equator reference := by
  refine ⟨⟨contDiff_const, fun _ => seed_spec⟩, fun _ _ => rfl, ?_⟩
  intro x
  have hvel (j : Fin 3) : (fun y => velocity 1 reference y j) = fun _ => 0 := by
    funext y
    change (1 : ℝ) * connection reference y j = 0
    simp [reference_connection]
  simp [divergence, hvel]

-- The Fréchet law gives a nonzero value on the first unit vector for the winding phase.
example :
    connectionForm (fun x => phase (windingLinear winding x) * reference x) 0
      (EuclideanSpace.single 0 1) = 1 := by
  have hq : DifferentiableAt ℝ reference (0 : SpatialPoint) := differentiableAt_const seed
  rw [connectionForm_left_phase hq (windingLinear winding).differentiableAt]
  simp only [add_apply, connectionForm_single,
    reference_connection, reference, (normSq_eq_one_iff seed).mpr seed_spec.1, one_smul, zero_add,
    (windingLinear winding).hasFDerivAt.fderiv, windingLinear_basis]
  norm_num [winding]

-- A nonzero winding is uniquely recovered even after multiplication by the constant phase i.
example :
    ∃! n : Fin 3 → ℤ,
      (∀ x j, connection (integerGauge (constantLeftGauge iAxis reference) winding) x j =
        connection reference x j + (n j : ℝ)) ∧
      integerGauge (constantLeftGauge iAxis reference) winding =
        integerGauge (constantLeftGauge
          (integerGauge (constantLeftGauge iAxis reference) winding 0 * star (reference 0))
          reference) n := by
  have hi : iAxis.imJ = 0 ∧ iAxis.imK = 0 := ⟨rfl, rfl⟩
  have h := coulombLift_phase_winding reference_lift winding iAxis norm_iAxis hi
  exact (coulombLift_unique_winding contDiff_const reference_lift h.1).2

example : connection (integerGauge (constantLeftGauge iAxis reference) winding) 0 0 = 1 := by
  have hi : iAxis.imJ = 0 ∧ iAxis.imK = 0 := ⟨rfl, rfl⟩
  rw [(coulombLift_phase_winding reference_lift winding iAxis norm_iAxis hi).2 0 0]
  simp [reference_connection, winding]

-- The trace uses all three real spatial directions.
example : divergence (fun x : SpatialPoint => x) 0 = 3 := by
  change divergence (id : SpatialPoint → SpatialPoint) 0 = 3
  rw [divergence_eq_trace_fderiv differentiableAt_id, fderiv_id]
  simp [LinearMap.trace_id]

-- An independent nonidentity phase changes the field but passes the one-point velocity test.
example :
    constantLeftGauge iAxis reference =
      constantLeftGauge (constantLeftGauge iAxis reference 0 * star (reference 0)) reference := by
  have hi : iAxis.imJ = 0 ∧ iAxis.imK = 0 := ⟨rfl, rfl⟩
  have hr : IsPeriodicCoulombLift equator (constantLeftGauge iAxis reference) :=
    ⟨⟨constantLeftGauge_contDiff _ _ reference_lift.1.1, fun x =>
      ⟨constantLeftGauge_norm _ norm_iAxis _ (fun _ => seed_spec.1) x,
        (constantLeftGauge_hopf _ norm_iAxis hi _ x).trans seed_spec.2⟩⟩,
      constantLeftGauge_periodic _ _ reference_lift.2.1,
      constantLeftGauge_solenoidal _ norm_iAxis hi _ reference_lift.1.1 reference_lift.2.2⟩
  have hvel : velocity (-2) (constantLeftGauge iAxis reference) 0 = velocity (-2) reference 0 := by
    ext j
    change (-2 : ℝ) * connection (constantLeftGauge iAxis reference) 0 j =
      (-2 : ℝ) * connection reference 0 j
    rw [constantLeftGauge_connection _ norm_iAxis hi _ reference_lift.1.1]
  apply coulombLift_constant_phase_of_velocity_gap contDiff_const reference_lift hr (-2) 0
  rw [hvel, sub_self, norm_zero]
  norm_num

private def sector : SourceMeanSectorResult :=
  ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨-1 / 2, 0, 1 / 2⟩⟩

/-- The zero mean lies strictly inside the half-shifted cell. -/
private theorem sector_certified :
    SourceMeanSectorCertificate (fun j => physicalCubeMean (fun x => connection reference x j))
      sector := by
  have hm (j : Fin 3) : physicalCubeMean (fun x => connection reference x j) = 0 := by
    simp only [reference_connection, physicalCubeMean_const]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    norm_num [hm, sector, RationalMeanInterval.radius, RationalMeanInterval.midpoint]
  · intro j
    exact Or.inr rfl
  · intro j
    norm_num [sector]
  · intro j
    norm_num [sector, hm]
  · intro n hn
    funext j
    apply meanCell_winding_unique (-1 / 2) 0
    · simpa only [hm, sector, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat] using hn j
    · norm_num [sector]

-- Both charts give representatives in the same certified cell. Their distinct origin seeds
-- make the transition nonidentity despite identical physical connections at every point.
example :
    ∃ north south : QuaternionField,
      IsPeriodicCoulombLift equator north ∧ IsPeriodicCoulombLift equator south ∧
      north 0 ≠ south 0 ∧ south = constantLeftGauge (seedChartTransition .north .south spin) north ∧
      ∀ x j, connection south x j = connection north x j := by
  obtain ⟨Q, hAtlas⟩ := coulomb_atlas_of_reference equator contDiff_const reference
    reference_lift.1 reference_lift.2.1 sector sector_certified
  obtain ⟨hQ, ht⟩ := hAtlas
  have hn := hQ .north north_valid
  have hs := hQ .south south_valid
  refine ⟨Q .north, Q .south, hn.1, hs.1, ?_, ht .north .south north_valid south_valid⟩
  rw [hn.2.2.1, hs.2.2.1]
  intro heq
  change exactChartSeed .north spin = exactChartSeed .south spin at heq
  have hpos := (exactChartSeed_spec .north spin rfl
    ((spinOfVector_norm _).trans (equator_unit 0)) north_valid).2.2
  have hzero : (exactChartSeed .south spin).re = 0 := by
    simp [exactChartSeed, southSeed, spin, sourceQuaternion, spinOfVector, equator]
  change (1 / 2 : ℝ) < (exactChartSeed .north spin).re at hpos
  rw [heq, hzero] at hpos
  norm_num at hpos

private def equatorJet : RationalJetSource := fun query j =>
  if query.1.2 = 0 then (if j = 1 then 1 else 0) else 0

/-- The derivative of the constant Euclidean source vanishes. -/
private theorem equator_fderiv (x : SpatialPoint) : fderiv ℝ equator x = 0 := by
  change fderiv ℝ (fun _ : SpatialPoint => EuclideanSpace.single 1 1) x = 0
  simp

/-- The rational sample has the exact equatorial value and zero first derivatives. -/
private theorem equatorJet_accurate : OriginalFirstJetAccurate equator equatorJet := by
  intro a b _
  constructor
  · intro j
    fin_cases j <;> simp [equatorJet, equator]
  · intro i j
    have hi : firstJetIndex i ≠ 0 := by
      intro he
      have hh := congrFun he i
      simp [firstJetIndex] at hh
    simp [equatorJet, hi, equator_fderiv]

-- The source-driven construction accepts the exact rational jet of the equatorial source.
example :
    ∃ result Q, sourceMeanSectorExecution equatorJet 0 0 = some result ∧
      IsCoulombAtlas equator (fun j => (result.choices j).shift) Q := by
  apply exists_coulomb_atlas_of_source equator contDiff_const equator_unit
    (fun _ _ => rfl) equatorJet equatorJet_accurate 0 0 (1 / 64)
    le_rfl le_rfl (by norm_num) _ ∅ (by simp) 1 (by norm_num) (by simp)
    (fun _ _ _ _ _ _ => rfl) (by norm_num)
  constructor
  · intro x hx j
    simp [equator_fderiv]
  · intro i x hx j
    have h : sourcePhysicalPartial equator i = fun _ => 0 := by
      funext y
      simp [sourcePhysicalPartial, equator_fderiv]
    simp [h]

#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.connectionForm_single
#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.norm_connectionForm_sub_le
#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.connectionForm_left_phase
#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.divergence_eq_trace_fderiv
#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.abs_divergence_le
#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.coulombLift_phase_winding
#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.coulombLift_unique_winding
#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.coulombLift_constant_phase_of_velocity_gap
#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.exists_robust_seed_chart
#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.exists_periodic_reference_in_seed_chart
#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.coulomb_atlas_of_reference
#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.exists_coulomb_atlas_of_source
#print axioms Qatlib.Concepts.EffectiveGauge.HopfAtlas.no_origin_continuous_lift_selector

end QatlibTests.HopfCoulombAtlasRegression
