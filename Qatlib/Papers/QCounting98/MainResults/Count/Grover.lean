/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Slots
public import Qatlib.Papers.QCounting98.MainResults.ActualCounting.OracleTransport
import Qatlib.Papers.AmpEstBrass00.MainResults.Fourier.Controlled

@[expose] public section

/-!
# A P-query implementation of the complete controlled power in Count, pp. 7–8
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Count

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

variable {I : Type} [Fintype I] [DecidableEq I] {P : ℕ}

/-- A logical state with a clean response bit, in the workspace bit-oracle layout. -/
def wired (ψ : QState (Fin P × I)) : QState ((I × Bool) × Fin P) :=
  relabelState (aeStandardLabels I P) (phaseFlagEmbed P ψ)

/-- The `P`-th slot is disabled on all legal labels. Its bit-oracle query is still
charged, so the implementation has the exact cost assigned to `C_F` in the paper. -/
def controlledWord (P : ℕ) (A : Matrix I I ℂ) (j : I) : Circuit ((I × Bool) × Fin P) :=
  standardAEWord P (schedule P A j P)

/-- The whole schedule implements the source controlled power on arbitrary input
superpositions, with the answer bit returned to zero. -/
theorem controlled_action (A : Matrix I I ℂ) (j : I) (F : I → Bool)
    (ψ : QState (Fin P × I)) :
    Run (workspaceBitOracle F) (controlledWord P A j) (wired ψ) =
      wired (ApplyGate (ControlledPowers (preparedAAIterate A j (sourceMarked F)) P) ψ) := by
  rw [controlledWord, wired, standardAE_run, schedule_action, aeControlledGate,
    phaseThresholdLoop_action]
  unfold wired
  congr 2
  funext p
  obtain ⟨m, i⟩ := p
  rw [Nat.min_eq_right m.isLt.le]
  simp [ApplyGate, Matrix.mulVec, dotProduct, ControlledPowers, Fintype.sum_prod_type]

/-- The word acts as `G_F^m` on a single basis label and an arbitrary data state. -/
theorem label_action (A : Matrix I I ℂ) (j : I) (F : I → Bool)
    (m : Fin P) (ψ : QState I) :
    Run (workspaceBitOracle F) (controlledWord P A j) (wired (TensorState (Ket m) ψ)) =
      wired (TensorState (Ket m) (ApplyGate (preparedAAIterate A j (sourceMarked F) ^ m.val) ψ)) := by
  rw [controlled_action, Qatlib.Papers.AmpEstBrass00.MainResults.Fourier.controlled]

/-- The two response-bit changes of basis per mark add `2P` fixed gates. -/
theorem controlled_resources (P : ℕ) (A : Matrix I I ℂ) (j : I)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    QueryCount (controlledWord P A j) = P ∧ GateCount (controlledWord P A j) = 7 * P ∧
      IsUnitaryCircuit (controlledWord P A j) := by
  obtain ⟨hq, hg, hu⟩ := schedule_resources P P A j hA
  unfold controlledWord
  rw [standardAE_queries, standardAE_gates, hq, hg]
  exact ⟨rfl, by omega, standardAE_unitary _ _ hu⟩

end Qatlib.Papers.QCounting98.MainResults.Count
