/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.GramReadout.ColumnPurification
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.Theorem13CorrectedHami

/-!
# Unitary preparation of a column Gram density

Any specified basis state of the two registers can be sent to the normalized conjugated
column amplitudes by a unitary. Discarding the feature register then prepares the
conventional Gram density. The existence proof supplies no gate decomposition or
data-loading complexity bound.
-/

@[expose] public section

namespace Qatlib.Concepts.CopyEvolution.GramReadout

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-- A unitary acting on a chosen basis state prepares the conjugated column vector and
its first-register marginal is the conventional Gram density. -/
theorem exists_column_preparation_unitary {r d : ℕ}
    (A : Matrix (Fin d) (Fin r) ℂ) (hA : A ≠ 0) (p₀ : Fin r × Fin d) :
    ∃ U : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ,
      U ∈ Matrix.unitaryGroup (Fin r × Fin d) ℂ ∧
      ApplyGate U (Ket p₀) = normalizedColumnState A ∧
      PartialTrace (outerProduct (ApplyGate U (Ket p₀))) = columnGramDensity A := by
  have hn := (normalized_iff_norm_toEuclidean_fromVec _).mpr (normalized_column_state A hA)
  obtain ⟨U, hU, hcol⟩ :=
    Qatlib.Concepts.CoherentSim.ResetDiscard.existsUnitaryColumn p₀ _ hn
  have hprep : ApplyGate U (Ket p₀) = normalizedColumnState A := by
    funext p
    rw [applyGate_eq_mulVec_ket]
    exact hcol p
  refine ⟨U, hU, hprep, ?_⟩
  rw [hprep, partial_trace_column_state]

end Qatlib.Concepts.CopyEvolution.GramReadout
