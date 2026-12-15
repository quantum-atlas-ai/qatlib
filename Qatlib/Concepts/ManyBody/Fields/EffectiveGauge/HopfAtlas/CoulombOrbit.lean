/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Fields.EffectiveGauge.HopfAtlas.ConnectionForm
public import Qatlib.Concepts.ManyBody.Fields.EffectiveGauge.HopfAtlas.GaugeUniqueness
public import Qatlib.Concepts.ManyBody.Fields.EffectiveGauge.HopfAtlas.SeedChartTransfer

@[expose] public section

/-!
# The residual orbit of a periodic Coulomb lift

The source is a smooth unit vector field in physical Euclidean coordinates. Periods
are fixed to \(2\pi\). Integer winding changes the connection by a constant vector,
whereas a constant left circle phase leaves it unchanged. This gives a quantitative
separation criterion even when velocities are known at only one spatial point.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion ContDiff

namespace Qatlib.Concepts.EffectiveGauge.HopfAtlas

open Qatlib.Concepts.EffectiveGauge.HopfAtlas

/-- A smooth periodic unit lift of a vector source whose physical connection is divergence-free. -/
def IsPeriodicCoulombLift (v : SpatialPoint → SpatialPoint) (q : QuaternionField) : Prop :=
  IsSmoothUnitLift (sourceQuaternion v) q ∧ IsPeriodicField q ∧ IsSolenoidal q

/-- Winding and a constant unit phase in the complex quaternion plane preserve the lift
conditions. The winding adds its integer coordinates to the physical connection everywhere. -/
theorem coulombLift_phase_winding {v : SpatialPoint → SpatialPoint} {q : QuaternionField}
    (hq : IsPeriodicCoulombLift v q) (n : Fin 3 → ℤ) (c : ℍ) (hc : ‖c‖ = 1)
    (hi : c.imJ = 0 ∧ c.imK = 0) :
    let r := integerGauge (constantLeftGauge c q) n
    IsPeriodicCoulombLift v r ∧ ∀ x j, connection r x j = connection q x j + (n j : ℝ) := by
  have hu : ∀ x, ‖q x‖ = 1 := fun x => (hq.1.2 x).1
  have hd := constantLeftGauge_contDiff c q hq.1.1
  have hn := constantLeftGauge_norm c hc q hu
  refine ⟨⟨⟨integerGauge_contDiff _ hd n, fun x => ⟨integerGauge_norm _ hn n x, ?_⟩⟩,
    integerGauge_periodic _ (constantLeftGauge_periodic c q hq.2.1) n,
    integerGauge_solenoidal _ hd hn (constantLeftGauge_solenoidal c hc hi q hq.1.1 hq.2.2) n⟩,
    ?_⟩
  · exact (integerGauge_hopf _ n x).trans
      ((constantLeftGauge_hopf c hc hi q x).trans (hq.1.2 x).2)
  · intro x j
    rw [integerGauge_connection _ hd hn, constantLeftGauge_connection c hc hi q hq.1.1]

/-- Two lifts of the same smooth source have a unique winding and their constant
left phase is the unit circle ratio at the origin. -/
theorem coulombLift_unique_winding {v : SpatialPoint → SpatialPoint} (hv : ContDiff ℝ ∞ v)
    {q r : QuaternionField} (hq : IsPeriodicCoulombLift v q) (hr : IsPeriodicCoulombLift v r) :
    let c := r 0 * star (q 0)
    (‖c‖ = 1 ∧ c.imJ = 0 ∧ c.imK = 0) ∧
      ∃! n : Fin 3 → ℤ,
        (∀ x j, connection r x j = connection q x j + (n j : ℝ)) ∧
        r = integerGauge (constantLeftGauge c q) n := by
  have huq : ∀ x, ‖q x‖ = 1 := fun x => (hq.1.2 x).1
  have hur : ∀ x, ‖r x‖ = 1 := fun x => (hr.1.2 x).1
  have hqv := fun x => (hq.1.2 x).2
  have hrv := fun x => (hr.1.2 x).2
  obtain ⟨n, hconn, hfield⟩ := sameSource_solenoidal_classification v hv q r
    hq.1.1 hr.1.1 huq hur hq.2.1 hr.2.1 hqv hrv hq.2.2 hr.2.2
  refine ⟨⟨sameHopf_ratio_norm _ _ (huq 0) (hur 0),
    sameHopf_ratio_components _ _ (huq 0) (hur 0) ((hrv 0).trans (hqv 0).symm)⟩,
    ⟨n, ⟨hconn, funext fun x => (hfield x).trans (mul_assoc _ _ _)⟩, ?_⟩⟩
  intro m hm
  funext j
  have he : (m j : ℝ) = (n j : ℝ) := by linarith [hm.1 0 j, hconn 0 j]
  exact_mod_cast he

/-- A nonzero winding separates velocities everywhere by at least the absolute physical
scale. A single measurement below that threshold forces a constant left phase. -/
theorem coulombLift_constant_phase_of_velocity_gap {v : SpatialPoint → SpatialPoint}
    (hv : ContDiff ℝ ∞ v) {q r : QuaternionField} (hq : IsPeriodicCoulombLift v q)
    (hr : IsPeriodicCoulombLift v r) (hbar : ℝ) (x : SpatialPoint)
    (hgap : ‖velocity hbar r x - velocity hbar q x‖ < |hbar|) :
    r = constantLeftGauge (r 0 * star (q 0)) q := by
  obtain ⟨_, n, ⟨hc, hf⟩, _⟩ := coulombLift_unique_winding hv hq hr
  have hn (j : Fin 3) : n j = 0 := by
    have hcoord : (velocity hbar r x - velocity hbar q x) j = hbar * (n j : ℝ) := by
      change hbar * connection r x j - hbar * connection q x j = _
      rw [hc x j]
      ring
    have h := (PiLp.norm_apply_le (velocity hbar r x - velocity hbar q x) j).trans_lt hgap
    rw [hcoord, Real.norm_eq_abs, abs_mul] at h
    have hscaled : |hbar| * |(n j : ℝ)| < |hbar| * 1 := by simpa only [mul_one] using h
    have hj : |(n j : ℝ)| < 1 := lt_of_mul_lt_mul_left hscaled (abs_nonneg _)
    have hl : (-1 : ℤ) < n j := by exact_mod_cast (abs_lt.mp hj).1
    have hh : n j < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hj).2
    omega
  calc
    r = integerGauge (constantLeftGauge (r 0 * star (q 0)) q) n := hf
    _ = constantLeftGauge (r 0 * star (q 0)) q := by
      rw [show n = 0 from funext hn]
      funext y
      simp [integerGauge, windingLinear_apply, phase]

end Qatlib.Concepts.EffectiveGauge.HopfAtlas
