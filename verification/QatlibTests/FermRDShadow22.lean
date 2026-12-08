/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FermRDShadow22.MainResults.OccupationTriple

/-! # Ordinary consumers of the diagonal three-particle measurement -/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.FermRDShadow22.MainResults

namespace QatlibTests.FermRDShadow22

/-- On the physical vacuum, the source's term has a different value from the printed sum. -/
theorem diagonal_vacuum_regression :
    tripleOccupation (0 : Fin 3) 1 2 (fun _ ↦ false) (fun _ ↦ false) ≠
      printedTripleZ (0 : Fin 3) 1 2 (fun _ ↦ false) (fun _ ↦ false) :=
  printed_triple_counterexample

/-- A single common occupation record gives the three-mode diagonal readout. -/
theorem three_mode_record (ρ U : Matrix (Reg 3) (Reg 3) ℂ) :
    Matrix.trace (tripleOccupation (0 : Fin 3) 1 2 * (U * ρ * Uᴴ)) =
      ∑ x : Reg 3, if x 0 ∧ x 1 ∧ x 2 then (U * ρ * Uᴴ) x x else 0 :=
  triple_measured_from_occupations ρ U 0 1 2 (by decide) (by decide) (by decide)

/-- The identity term shifts the expectation on every normalized three-mode state. -/
theorem normalized_expectation (ρ : Matrix (Reg 3) (Reg 3) ℂ) (hρ : Matrix.trace ρ = 1) :
    Matrix.trace (tripleOccupation (0 : Fin 3) 1 2 * ρ) =
      Matrix.trace (printedTripleZ (0 : Fin 3) 1 2 * ρ) + (1 / 8 : ℂ) :=
  triple_expectation_offset ρ hρ 0 1 2 (by decide) (by decide) (by decide)

end QatlibTests.FermRDShadow22
