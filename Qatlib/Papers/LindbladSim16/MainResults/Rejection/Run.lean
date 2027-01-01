/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Physical

@[expose] public section

/-!
# End-to-end accuracy of the explicit sampling simulator
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Rejection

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


open Qatlib.Papers.LindbladSim16.MainResults.Refinement (prob)
open scoped Classical

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {h a c : ℕ} {U : Matrix I I ℂ} {V : Matrix J J ℂ}

open Qatlib.Papers.LindbladSim16.MainResults.Draw (Budget coin total categorical slot trial Trial)

variable {W : Matrix (Fin r) (Fin r) ℂ} {o : Fin r} {z : I}
  {w : I → ℝ} {F : ℕ → ℝ} {M : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Draw
  (pass output jumpTable jumpPrior jumpTrial keep)
open Qatlib.Papers.LindbladSim16.MainResults.Conditional
  (Jump Marked Record Selects purifier good proposal coefficients marks driftTable driftPrior driftTrial)
open Qatlib.Papers.LindbladSim16.MainResults.Mass
  (normalization background freeMass activeMass)

variable (L : Lists D m q) {t : ℝ}
set_option synthInstance.maxSize 4096

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth grid dyadic)
open Qatlib.Papers.LindbladSim16.MainResults.Completion (raw)

/-- Run every segment from independent blank records and discard its
proposal registers. All matrices of the proposal and amplifier are fixed. -/
def simulation (t ε : ℝ) :=
  let k := segments L.scale t
  let a := allowance k ε
  let h := Truncation.slots a
  let b := depth a
  segment L (interval t k (grid a)) b h ^ k

theorem simulation_eq (ht : 0 ≤ t) (ε : ℝ) : simulation L t ε = (dyadic L ht ε).map := by
  let k := segments L.scale t
  let a := allowance k ε
  have hs := short_interval t L.scale (segments_pos _ _) (Refinement.grid_pos a) (segments_le _ _)
  have he := physical (b:=depth a) L (interval_nonneg ht k (grid a)) hs (Truncation.slots a)
  rw [dyadic,run_replicate]
  exact congrArg (· ^ k) he

theorem simulation_bound {ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    finiteDiamondNorm (simulation L t ε - L.spec.flow t ht) ≤ ENNReal.ofReal ε := by
  rw [simulation_eq L ht ε]
  exact Refinement.dyadic_bound L ht he

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
