/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RdmFewMeas23.MainResults.SettingRecords

/-! # Ordinary consumers of occupied-pair shadow records -/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner
open Qatlib.Papers.RdmShadowOpt24.MainResults
open Qatlib.Papers.RdmFewMeas23.MainResults

namespace QatlibTests.RdmFewMeas23

/-- The exact real setting makes the scalar index counterexample independent of conjugation. -/
theorem identity_setting_regression :
    printedShadowEntry 1 (pairDensity fullPairDensity) 0 1 ≠
      measuredPair fullPairDensity (1 : Matrix (Reg 2) (Reg 2) ℂ) (0,1) :=
  printed_index_counterexample

/-- The complex phase independently tests the ordinary transpose in the matrix formula. -/
theorem complex_setting_regression :
    let K := orderedPairRotation (NormedSpace.exp quarterOrbitalGenerator)
    (K * pairDensity fullPairDensity * Kᵀ) (0,1) (0,1) ≠
      measuredPair fullPairDensity (NormedSpace.exp quarterFockGenerator) (0,1) :=
  quarter_phase_printed_transpose

/-- A single fixed-setting record supplies the mean of every pair coordinate. -/
theorem single_setting_record {n : ℕ} (ρ U : Matrix (Reg n) (Reg n) ℂ) :
    (fun pq : {pq : Fin n × Fin n // pq.1 ≠ pq.2} ↦ measuredPair ρ U pq.1) =
      fun pq ↦ ∑ x : Reg n, if occupationPairs x pq then (U * ρ * Uᴴ) x x else 0 :=
  occupation_pairs_means ρ U

/-- Ordered pair labels count coordinates of a common record. -/
theorem four_mode_record_slots : (Finset.univ : Finset (Fin 4)).offDiag.card = 12 := by
  exact (ordered_pair_slot_count 4).trans (by decide)

end QatlibTests.RdmFewMeas23
