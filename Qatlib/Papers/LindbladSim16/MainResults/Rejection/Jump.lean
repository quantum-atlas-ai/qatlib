/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Trial

@[expose] public section

/-!
# One exact amplification for the physical purifier register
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

/-- Separable jump proposal using the original coefficient table. -/
def jumpLoad (t : ℝ) (W : Matrix (Fin r) (Fin r) ℂ) (h : ℕ) :=
  propose W none (jumpTable L t) (jumpPrior L t r h)
    (normalization (background L t) (t*L.v) r h) h

/-- The jump unitary on the physical proposal and its live bit. -/
def jumps (t : ℝ) (W : Matrix (Fin r) (Fin r) ℂ) (o : Fin r) (h : ℕ) :=
  step (jumpLoad L t W h) (blank o none h) (pass none)

theorem jumpLoad_unitary (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2)
    (hu : W ∈ Matrix.unitaryGroup _ ℂ) (h : ℕ) :
    jumpLoad L t W h ∈ Matrix.unitaryGroup _ ℂ :=
  propose_unitary hu none (Draw.jump_nonneg L t) (Draw.jump_ok L ht hs h)

theorem jumps_unitary (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2)
    (hu : W ∈ Matrix.unitaryGroup _ ℂ) (o : Fin r) (h : ℕ) :
    jumps L t W o h ∈ Matrix.unitaryGroup _ ℂ :=
  step_unitary _ _ (jumpLoad_unitary L ht hs hu h)

theorem jumps_prob (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2)
    (hu : W ∈ Matrix.unitaryGroup _ ℂ) (ho : ∀ i, prob W o i = 1/(r:ℝ)) (h : ℕ) :
    prob (jumps L t W o h) (blank o none h) =
      Draw.accepted (jumpTrial L t r h) (pass none) := by
  have he : prob (jumpLoad L t W h) (blank o none h) = jumpTrial L t r h :=
    propose_prob ho none (Draw.jump_nonneg L t) (Draw.jump_ok L ht hs h)
  have hh := Draw.jump_quarter L ht (Nat.zero_le o.val |>.trans_lt o.isLt) hs h
  rw [←he] at hh
  rw [jumps,step_law _ _ (jumpLoad_unitary L ht hs hu h) hh,he]

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
