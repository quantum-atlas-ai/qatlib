/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Refinement.Model

@[expose] public section

/-!
# Refinement preserves the channel after dilution and amplification
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Refinement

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


open Qatlib.Papers.LindbladSim16.MainResults.Completion

variable {H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]

variable {G : J × A → Operator D} {B : J → Matrix A A ℂ} {P : Matrix J J ℂ}
variable {j₀ : J} {z : A}
variable {U : I × H → Operator D} {C : I → Matrix H H ℂ} {Q : Matrix I I ℂ}
variable {i₀ : I} {w : H}

variable {R : Rows D I H}

variable (h : Models G B P j₀ z R i₀ w)
variable (hG : ∀ x, G x ∈ Matrix.unitaryGroup _ ℂ)
  (hB : ∀ j, B j ∈ Matrix.unitaryGroup _ ℂ) (hP : P ∈ Matrix.unitaryGroup _ ℂ)

/-- The original root fixes the dilution angle independently of the
number of redundant records used by the physical preparation. -/
def stage (R : Rows D I H) (V : Gate (J × A) D) (r : ℕ) : Gate (Tape J A r) D :=
  fresh (series V r) (dilute D (R.root^r / 2))

omit [DecidableEq I] [DecidableEq H] in
theorem stage_unitary {V : Gate (J × A) D} (hv : V ∈ Matrix.unitaryGroup _ ℂ)
    (hs : R.weight^r ≤ 4) :
    stage R V r ∈ Matrix.unitaryGroup _ ℂ :=
  fresh_unitary (series_unitary hv r)
    (dilute_unitary _ (dilution_nonneg R r) (dilution_le R hs))

include h hG hB hP in
/-- The complete physical output agrees, on every input operator,
after any number of row repetitions followed by one amplification. -/
theorem Models.physical (hp : 0 < R.weight) (hs : R.weight^r ≤ 4) :
    raw (full (stage R (operation G B P) r) (initial j₀ z r) (success z r)) (initial j₀ z r) =
      (simulated R i₀ w hp hs).map := by
  apply same_output (stage_unitary (operation_unitary _ _ _ hG hB hP) hs)
    (batch_unitary R i₀ w hp hs)
  · rw [stage,batch,initial,initial,raw_fresh,raw_fresh,raw_series,raw_series,h.raw_eq hB]
  · unfold success
    rw [stage,batch,initial,initial,accepted_fresh,accepted_fresh,
      accepted_series,accepted_series,h.accepted_eq]

end Qatlib.Papers.LindbladSim16.MainResults.Refinement
