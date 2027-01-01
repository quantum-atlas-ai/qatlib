/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Basis
public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Many
public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Select

@[expose] public section

/-!
# Only the drift coin requires access to the jump count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Proposal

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


open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (timeBits timeCode uniform)

variable {h a c k l : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Draw (Trial Sample)
open Qatlib.Papers.LindbladSim16.MainResults.Conditional (Jump Marked Record)

open Qatlib.Papers.LindbladSim16.MainResults.Rejection
  (load propose coin_unitary count_unitary category_unitary uniform_compiles repeat_compile)
open Qatlib.Papers.LindbladSim16.MainResults.Draw
  (Budget categorical coin total)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {e : I ↪ Reg a} {f : J ↪ Reg b} {d : K ↪ Reg c} {p : I → J}

theorem from_control (hp : Reads e f p) (hn : 0 < b+c)
    (U : J → Matrix K K ℂ) (hu : ∀ i, U i ∈ Matrix.unitaryGroup _ ℂ) :
    Compiles (pair e d) (select (fun i => U (p i))) (denseCost (b+c)) :=
  hp.control (dense _ hn (select_unitary _ hu))

/-- Multiply-controlled live bit, followed by a fixed preparation on
the independent count and slot registers. -/
theorem control_trial {e : K ↪ Reg a} {p' : K → Fin (h+1)} (hp : Reads e (countCode h) p')
    (z : I) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {F : ℕ → ℝ} {Y : ℕ → ℝ}
    (hb : ∀ k, Budget h F (Y k)) (b : ℕ) :
    Compiles (pair e (trialCode I b h))
      (select (fun i => propose (uniform b) z w F (Y (p' i)) h))
      (denseCost (width (h+1)+1) + sampleCost (Fintype.card I) b h) := by
  let V := fun k : Fin (h+1) => load false (coin (total h F/(4*Y k)))
  have hc := from_control (d:=digit) hp (by omega) V (fun k => coin_unitary (hb k).coin)
  exact control_tensor hc (control_constant e (compile_draw z hw (hb 0) b))

variable (L : Lists D m q) {t : ℝ}

theorem drift_compiles (ht : 0 ≤ t) (hs : ((2^b:ℕ):ℝ)*(t*L.scale) ≤ Real.log 2)
    (h : ℕ) :
    Compiles (pair (jumpCode m b h) (trialCode (Label m q) b h))
      (select (fun p : Jump m (2^b) h => Rejection.driftLoad L t (uniform b) h p.2.1))
      (denseCost (width (h+1)+1) + sampleCost (Fintype.card (Label m q)) b h) :=
  control_trial (readCount _ _ _) _ (Conditional.drift_nonneg L t)
    (Y:=fun k => Mass.freeMass (Mass.background L t) (2^b-k) (h-k))
    (Conditional.drift_ok L ht hs h) b

end Qatlib.Papers.LindbladSim16.MainResults.Proposal
