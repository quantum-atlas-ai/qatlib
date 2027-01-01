/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Program

@[expose] public section

/-!
# Paid Boolean-oracle queries, matrix gates and normalization of Count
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

/-- The optional discarded measurement can be omitted. The remaining program has two fixed
outer gates and seven fixed matrix gates for each of its `P` paid Boolean-oracle slots. -/
theorem resources (hP : 0 < P) (B : Matrix (Fin P) (Fin P) ℂ) (A : Matrix I I ℂ)
    (j : I) (hB : B ∈ Matrix.unitaryGroup (Fin P) ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    QueryCount (word B A j) = P ∧ GateCount (word B A j) = 7 * P + 2 ∧
      IsUnitaryCircuit (word B A j) := by
  obtain ⟨hq, hg, hu⟩ := controlled_resources P A j hA
  refine ⟨?_, ?_, ?_⟩
  · simp [word, queryCount_append, prepare, finish, standardAE_queries, hq]
  · simp [word, gateCount_append, prepare, finish, standardAE_gates, hg]
    omega
  rw [word, isUnitaryCircuit_append, isUnitaryCircuit_append]
  refine ⟨⟨standardAE_unitary _ _ ?_, hu⟩, standardAE_unitary _ _ ?_⟩
  · exact (isUnitaryCircuit_gate _ _).mpr
      ⟨tensorGate_unitary hB (tensorGate_unitary (by simp) hA), isUnitaryCircuit_nil⟩
  exact (isUnitaryCircuit_gate _ _).mpr
    ⟨tensorGate_unitary (qftMatrix_unitary hP) (by simp), isUnitaryCircuit_nil⟩

/-- The complete state after Step 4 is normalized for every input function. -/
theorem normalized (B : Matrix (Fin P) (Fin P) ℂ) (A : Matrix I I ℂ)
    (b : Fin P) (j : I) (F : I → Bool)
    (hB : B ∈ Matrix.unitaryGroup (Fin P) ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    Normalized (Run (workspaceBitOracle F) (word B A j) (Ket ((j, false), b))) :=
  (resources ((Nat.zero_le b.val).trans_lt b.isLt) B A j hB hA).2.2.normalized_run
    (workspaceBitOracle_unitary _) (normalized_ket _)

end Qatlib.Papers.QCounting98.MainResults.Count
