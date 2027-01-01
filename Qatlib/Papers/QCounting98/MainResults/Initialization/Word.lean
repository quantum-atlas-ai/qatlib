/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Accuracy

@[expose] public section

/-!
# Reading the preparation instruction literally in Theorem 6, p. 10
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Initialization

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath.Reflection
open Finset
open scoped Classical
open Qatlib.Papers.QCounting98.MainResults.Count

/-- No basis state is marked. The intended initial amplitude is zero. -/
def noMarks : Bool → Bool := fun _ => false

/-- Keep the Walsh gate of Step 1 and replace only the controlled iterate in Step 2,
as a literal reading of the two stated replacements in Theorem 6 would do. Use the
identity for `A` and a two-qubit phase clock. -/
def unchanged : Circuit ((Bool × Bool) × Fin 4) :=
  prepare (walsh 2).gate Hadamard ++
    controlledWord 4 (1 : Matrix Bool Bool ℂ) false ++ finish Bool 4

/-- The Grover iterate for this test has no ancillary input or high-rank ambiguity. -/
def iterate : Matrix Bool Bool ℂ :=
  preparedAAIterate 1 false (sourceMarked noMarks)

/-- The literal alternative is a genuine four-query unitary circuit. -/
theorem legal : IsUnitaryCircuit unchanged ∧ QueryCount unchanged = 4 := by
  have hc := controlled_resources 4 (1 : Matrix Bool Bool ℂ) false (by simp)
  unfold unchanged
  refine ⟨?_, ?_⟩
  · rw [isUnitaryCircuit_append, isUnitaryCircuit_append]
    refine ⟨⟨standardAE_unitary _ _ ?_, hc.2.2⟩, standardAE_unitary _ _ ?_⟩
    · exact (isUnitaryCircuit_gate _ _).mpr
        ⟨tensorGate_unitary (walsh 2).unitary (tensorGate_unitary (by simp) hadamard_unitary),
          isUnitaryCircuit_nil⟩
    exact (isUnitaryCircuit_gate _ _).mpr
      ⟨tensorGate_unitary (qftMatrix_unitary (by decide : 0 < 4)) (by simp), isUnitaryCircuit_nil⟩
  simp [queryCount_append, prepare, finish, standardAE_queries, hc.1]

/-- The output state on the unmodified Walsh input. -/
theorem execute :
    Run (workspaceBitOracle noMarks) unchanged (Ket ((false, false), 0)) =
      wired (ApplyGate (TensorGate (QFTMatrix 4) (1 : Matrix Bool Bool ℂ))
        (ApplyGate (ControlledPowers iterate 4) (TensorState (Uniform (Fin 4)) Plus))) := by
  rw [unchanged, run_append, run_append]
  have hp := prepare_action (P := 4) (walsh 2).gate Hadamard 0 false noMarks (walsh 2).prepares
  rw [hp, controlled_action, finish_action, preparedAAState, applyGate_hadamard_ket_false]
  rfl

/-- The intended algorithm has marked probability zero. -/
theorem target : MeasureProb (preparedAAState 1 false) (sourceMarked noMarks) = 0 := by
  simp [MeasureProb, sourceMarked, noMarks]

/-- The actual clock marginal equals the inverse-sign QPE marginal at the negated
label, evaluated on the unchanged initial Walsh state. -/
theorem probability (z : Fin 4) :
    MeasureProb (Run (workspaceBitOracle noMarks) unchanged (Ket ((false, false), 0)))
      (univ.filter (fun x => x.2 = z)) = ∑ i, ‖qpeOutput 4 iterate Plus (mirror z, i)‖ ^ 2 := by
  rw [execute, wired_label]
  simp_rw [positive_row]
  have h : Uniform (Fin 4) = fun _ => (Real.sqrt (4 : ℝ) : ℂ)⁻¹ := by
    unfold Uniform
    rw [Fintype.card_fin, Nat.cast_ofNat]
  rw [h]
  rfl

end Qatlib.Papers.QCounting98.MainResults.Initialization
