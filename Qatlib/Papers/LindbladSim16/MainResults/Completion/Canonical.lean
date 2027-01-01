/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Laws
public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Stages

@[expose] public section

/-!
# The original source row and all preparation-equivalent replacements
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Completion

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Encoding

variable {r : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Addressed
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair Realized)

variable {A : Type} {u v : ℕ}


variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
variable {R : Rows D J A} {j₀ : J} {z : A}
variable {B P : Matrix (J × A) (J × A) ℂ}


/-- The exact phased controlled table on the joint address. -/
def table (R : Rows D J A) (x : J × A) := Native.branchGate R x.1 x.2

omit [DecidableEq J] [Fintype J] [DecidableEq A] in
theorem table_unitary (R : Rows D J A) (x : J × A) :
    table R x ∈ Matrix.unitaryGroup _ ℂ := by
  rw [table,Native.branchGate]
  split
  · exact phaseAbsorbed_unitary _ _ (R.unitary _) _
  · exact one_mem _

/-- Canonical conditional indicator gate. -/
def referenceB (R : Rows D J A) (z : A) := select (Native.prep R z)

/-- Canonical purifier gate on the same register. -/
def referenceP (R : Rows D J A) (j₀ : J) :=
  nonnegativePrepare R.mu j₀ ⊗ₖ (1 : Matrix A A ℂ)

theorem canonical (R : Rows D J A) (j₀ : J) (z : A) :
    R.circuit j₀ z = row (table R) (referenceB R z) (referenceP R j₀) := by
  rw [Native.row_control,Native.mux,row,forward,referenceB,referenceP]
  have he (B P : Matrix (J × A) (J × A) ℂ) :
      prepareRegister (I:=Fin D) (B*P) = prepareRegister B * prepareRegister P := by
    rw [prepareRegister,prepareRegister,prepareRegister,←Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  rw [he]
  simp only [Matrix.mul_assoc]
  rfl

/-- The replacement need only meet the prescribed measurement
probabilities and be unitary on the logical control space. -/
def Matches (R : Rows D J A) (j₀ : J) (z : A)
    (B P : Matrix (J × A) (J × A) ℂ) :=
  B ∈ Matrix.unitaryGroup _ ℂ ∧ P ∈ Matrix.unitaryGroup _ ℂ ∧
    IndicatorLaw R z B ∧ PurifierLaw R j₀ z P

theorem Matches.unitary (h : Matches R j₀ z B P) :
    row (table R) B P ∈ Matrix.unitaryGroup _ ℂ :=
  row_unitary (table_unitary R) h.1 h.2.1

theorem Matches.raw (h : Matches R j₀ z B P) :
    Completion.raw (row (table R) B P) (j₀,z) = Completion.raw (R.circuit j₀ z) (j₀,z) := by
  rw [canonical]
  exact raw_same _ h.1 (select_unitary _ (Native.prep_unitary R z)) h.2.2.1 h.2.2.2
    (fun _ _ => rfl) (fun _ => rfl)

theorem Matches.accepted (h : Matches R j₀ z B P) :
    Completion.accepted (row (table R) B P) (j₀,z) (passed z) =
      Completion.accepted (R.circuit j₀ z) (j₀,z) (passed z) := by
  rw [canonical]
  exact accepted_same _ h.2.2.1 h.2.2.2 (fun _ _ => rfl) (fun _ => rfl)

end Qatlib.Papers.LindbladSim16.MainResults.Completion
