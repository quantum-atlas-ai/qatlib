/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CoherentReset26.MainResults.VacuumReset

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.CoherentReset26.MainResults
open scoped Matrix ComplexOrder

namespace QatlibTests.CoherentResetVacuum

/-- A normalized one-particle covariance becomes nonpositive after the cross-preserving reset. -/
theorem physical_vacuum_boundary :
    beforeReset.PosSemidef ∧ beforeReset.trace = 1 ∧
      ¬ (vacuumEC beforeReset).PosSemidef :=
  ⟨before_reset_physical.1, before_reset_physical.2, vacuum_ec_not_posSemidef⟩

/-- The balanced witness is independent of the source's compact-versus-indexed ambiguity. -/
theorem both_source_laws :
    compactCovariance balancedUnitary (particleCovariance systemParticle) = beforeReset ∧
      indexedCovariance balancedUnitary (particleCovariance systemParticle) = beforeReset :=
  before_reset_matches_both

/-- A different physical unitary separates the two printed evolution formulas. -/
theorem index_convention_boundary :
    rotationUnitary ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      compactCovariance rotationUnitary (particleCovariance systemParticle) 0 1 =
        (-1 / 2 : ℂ) ∧
      indexedCovariance rotationUnitary (particleCovariance systemParticle) 0 1 =
        (1 / 2 : ℂ) :=
  ⟨rotation_is_unitary, rotation_formulas_disagree⟩

end QatlibTests.CoherentResetVacuum
