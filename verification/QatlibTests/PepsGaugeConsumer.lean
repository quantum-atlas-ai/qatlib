module

import Qatlib.Papers.PerezCan09.MainResults.TorusWitness

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.PerezCan09.MainResults.TorusWitness

/-- A plain import consumes the finite nonzero injective counterexample and both gauge solutions. -/
theorem use_injective_torus :
    Function.Injective oneSiteRegion ∧
    periodicAmplitude allZeroPhysical = 1 ∧
    (5 * 1 < (10 : ℕ) ∧ 5 * 1 < (10 : ℕ)) ∧
    ∃ y₁ y₂ z : LegMatrixˣ, y₁ ≠ y₂ ∧
      IsGaugeForEqualTensors y₁ z ∧ IsGaugeForEqualTensors y₂ z :=
  injective_torus_counterexample

#print axioms use_injective_torus
#print axioms one_site_region_eq
#print axioms periodic_amplitude_all_zero
#print axioms scalar_gauge_tensor
#print axioms doubled_gauge_ne_identity
#print axioms loop_phase_counterexample
#print axioms row_factor_counterexample
