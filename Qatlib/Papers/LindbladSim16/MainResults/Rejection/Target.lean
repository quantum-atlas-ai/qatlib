/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Conditional
public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Programs

@[expose] public section

/-!
# The two exact subroutines attain the physical channel criterion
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

/-- Conditional rejection. An arbitrary unreachable row still receives
a unitary, whether or not its acceptance probability is one quarter. -/
def indicators (t : ℝ) (W : Matrix (Fin r) (Fin r) ℂ) (o : Fin r) (p : Jump m r h) :=
  step (conditional L t W p) (empty m q h o) (good (purifier p) (zeroLabel m q))

theorem indicators_unitary (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2)
    (hu : W ∈ Matrix.unitaryGroup _ ℂ) (o : Fin r) (p : Jump m r h) :
    indicators L t W o p ∈ Matrix.unitaryGroup _ ℂ :=
  step_unitary _ _ (conditional_unitary L ht hs hu p)

theorem indicators_prob (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2)
    (hu : W ∈ Matrix.unitaryGroup _ ℂ) (ho : ∀ i, prob W o i = 1/(r:ℝ))
    (p : Jump m r h) (hp : keep none p.2) (hm : 0 < activeMass L t (purifier p)) :
    prob (indicators L t W o p) (empty m q h o) =
      Draw.accepted (proposal L t p.2) (good (purifier p) (zeroLabel m q)) := by
  have hh := Conditional.quarter L ht (Nat.zero_le o.val |>.trans_lt o.isLt) hs hp hm
  have he := conditional_prob L ht hs ho p
  rw [←he] at hh
  rw [indicators,purifier,step_law _ _ (conditional_unitary L ht hs hu p) hh,he]

/-- A single uniform time preparation and a valid chronological
selection now suffice to specify the logical simulator completely. -/
theorem target (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2)
    (hu : W ∈ Matrix.unitaryGroup _ ℂ) (ho : ∀ i, prob W o i = 1/(r:ℝ))
    {G : Record m q r h → Operator D} (hg : Selects L t G) :
    Refinement.Target G (indicators L t W o) (jumps L t W o h)
      (blank o none h) (empty m q h o) L t r h :=
  Conditional.target L ht (Nat.zero_le o.val |>.trans_lt o.isLt) hs
    (jumps_prob L ht hs hu ho h) (indicators_prob L ht hs hu ho) hg

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
