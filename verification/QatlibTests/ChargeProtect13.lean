module

public import Qatlib.Papers.ChargeProtect13.MainResults.InterpolationGap

/-! # Strict consumers for the continuum interpolation gap -/

public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ChargeProtect13.MainResults

namespace QatlibTests.ChargeProtect13

/-- The claimed unit lower bound fails for an admissible momentum in both lower-dimensional slices. -/
theorem endpoint_refutes_unit_bound :
    ∃ lambda ∈ Set.Icc (0 : ℝ) Real.pi, ∃ k : Fin 4 → ℝ,
      k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0 ∧ squaredEnergy lambda k < 1 :=
  ⟨Real.pi, sharp_endpoint.1, endpointMomentum,
    endpoint_momentum_restrictions.1, endpoint_momentum_restrictions.2.1,
    endpoint_momentum_restrictions.2.2, sharp_endpoint.2.2⟩

/-- Every allowed real parameter and momentum has a strictly positive energy magnitude. -/
theorem interpolation_stays_gapped (lambda : ℝ) (k : Fin 4 → ℝ) :
    0 < energyMagnitude lambda k :=
  (energy_magnitude_lower lambda k).2

end QatlibTests.ChargeProtect13
