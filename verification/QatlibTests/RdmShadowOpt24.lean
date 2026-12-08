/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RdmShadowOpt24.MainResults.RotatedReadout

/-! # Ordinary consumers of the complex orbital two-body readout -/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner
open Qatlib.Papers.RdmShadowOpt24.MainResults

namespace QatlibTests.RdmShadowOpt24

/-- An arbitrary physical orbital rotation supplies the diagonal shadow constraint. -/
theorem rotated_number_record {n : ℕ} (ρ U : Matrix (Reg n) (Reg n) ℂ)
    (u : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1) (hu : ActsOnCreation U u)
    (pq : Fin n × Fin n) :
    measuredPair ρ U pq =
      (orderedPairRotation u * pairDensity ρ * (orderedPairRotation u)ᴴ) pq pq :=
  measured_pair_adjoint ρ U u hU hu pq

/-- The same quantum observable is the total mass of the corresponding basis records. -/
theorem occupation_record_pair {n : ℕ} (ρ U : Matrix (Reg n) (Reg n) ℂ)
    (p q : Fin n) (hpq : p ≠ q) :
    measuredPair ρ U (p,q) =
      ∑ x : Reg n, if x p ∧ x q then (U * ρ * Uᴴ) x x else 0 :=
  measured_pair_from_occupations ρ U p q hpq

/-- The source's bra label is the row of the single-shot inverse operator. -/
theorem inverse_record_labels {I : Type} [Fintype I] (R E : Matrix I I ℂ)
    (hE : Eᴴ = E) (pq rs : I) :
    star (indexedInverseEntry R E pq rs) = indexedInverseEntry R E rs pq :=
  inverse_entry_conjugate R E hE pq rs

/-- The literal complex transpose fails for a physical doubly occupied record. -/
theorem imaginary_mode_phase_regression :
    let K := orderedPairRotation (orbitalPhase (0 : Fin 2) Complex.I)
    (K * pairDensity fullPairDensity * Kᵀ) (0,1) (0,1) ≠
      measuredPair fullPairDensity (occupationPhase 0 Complex.I) (0,1) :=
  complex_transpose_counterexample

end QatlibTests.RdmShadowOpt24
