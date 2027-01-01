/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Loads

@[expose] public section

/-!
# Tensor-product unitary for a finite proposal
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

/-- The initial basis word for an independent draw. -/
def blank (o : Fin r) (z : I) (h : ℕ) : Trial I r h :=
  (false,0,fun _ => (o,z))

/-- Load the live coin, the count and all time/label pairs independently. -/
def propose (W : Matrix (Fin r) (Fin r) ℂ) (z : I) (w : I → ℝ)
    (F : ℕ → ℝ) (M : ℝ) (h : ℕ) : Matrix (Trial I r h) (Trial I r h) ℂ :=
  load false (coin (total h F/(4*M))) ⊗ₖ
    (load (0 : Fin (h+1)) (fun i => F i / total h F) ⊗ₖ
      slots (fun _ => W ⊗ₖ load z (categorical z w)))

theorem propose_unitary (hu : W ∈ Matrix.unitaryGroup _ ℂ) (z : I)
    (hw : ∀ x, 0 ≤ w x) (hb : Budget h F M) :
    propose W z w F M h ∈ Matrix.unitaryGroup _ ℂ :=
  tensor_unitary (coin_unitary hb.coin)
    (tensor_unitary (count_unitary hb)
      (slots_unitary _ (fun _ => tensor_unitary hu (category_unitary z hw))))

theorem propose_prob (ho : ∀ i, prob W o i = 1/(r:ℝ)) (z : I)
    (hw : ∀ x, 0 ≤ w x) (hb : Budget h F M) :
    prob (propose W z w F M h) (blank o z h) = trial (slot r z w) F M := by
  funext x
  rw [propose,tensor_prob,tensor_prob,slots_prob]
  simp only [blank,tensor_prob,ho,load_prob false (coin_nonneg hb.coin),
    load_prob _ (count_nonneg hb),load_prob _ (Draw.categorical_nonneg z hw),trial,
    Draw.base,slot]

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
