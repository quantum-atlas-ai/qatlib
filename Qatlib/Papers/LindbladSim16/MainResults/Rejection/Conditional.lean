/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Jump

@[expose] public section

/-!
# Proposal unitary for each conditional indicator distribution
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

/-- Slotwise coherent marks. Each mark depends only on one jump label. -/
def markLoad (t : ℝ) (j : Option (Fin m)) :=
  load (zeroLabel m q) (categorical (zeroLabel m q) (coefficients L t j))

theorem markLoad_unitary (t : ℝ) (j : Option (Fin m)) :
    markLoad L t j ∈ Matrix.unitaryGroup _ ℂ :=
  category_unitary _ (fun _ => norm_nonneg _)

theorem markLoad_prob (t : ℝ) (j : Option (Fin m)) (a : Label m q) :
    prob (markLoad L t j) (zeroLabel m q) a =
      categorical (zeroLabel m q) (coefficients L t j) a :=
  load_prob _ (Draw.categorical_nonneg _ (fun _ => norm_nonneg _)) _

/-- Load an independent drift proposal, with one live coin controlled
only by the bounded jump count. -/
def driftLoad (t : ℝ) (W : Matrix (Fin r) (Fin r) ℂ) (h k : ℕ) :=
  propose W (zeroLabel m q) (driftTable L t) (driftPrior L t r)
    (freeMass (background L t) (r-k) (h-k)) h

theorem driftLoad_unitary (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2)
    (hu : W ∈ Matrix.unitaryGroup _ ℂ) (h k : ℕ) :
    driftLoad L t W h k ∈ Matrix.unitaryGroup _ ℂ :=
  propose_unitary hu _ (Conditional.drift_nonneg L t) (Conditional.drift_ok L ht hs h k)

theorem driftLoad_prob (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2)
    (ho : ∀ i, prob W o i = 1/(r:ℝ)) (h k : ℕ) :
    prob (driftLoad L t W h k) (blank o (zeroLabel m q) h) = driftTrial L t r h k :=
  propose_prob ho _ (Conditional.drift_nonneg L t) (Conditional.drift_ok L ht hs h k)

/-- The indicator workspace starts before either preparation. -/
def empty (m q h : ℕ) (o : Fin r) : Marked m q r h :=
  (blank o (zeroLabel m q) h,fun _ => zeroLabel m q)

/-- The independent drift and mark preparations. -/
def conditional (t : ℝ) (W : Matrix (Fin r) (Fin r) ℂ) (p : Jump m r h) :=
  driftLoad L t W h p.2.1 ⊗ₖ slots (fun i => markLoad L t (p.2.2 i).2)

theorem conditional_unitary (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2)
    (hu : W ∈ Matrix.unitaryGroup _ ℂ) (p : Jump m r h) :
    conditional L t W p ∈ Matrix.unitaryGroup _ ℂ :=
  tensor_unitary (driftLoad_unitary L ht hs hu h p.2.1)
    (slots_unitary _ (fun _ => markLoad_unitary L t _))

theorem conditional_prob (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2)
    (ho : ∀ i, prob W o i = 1/(r:ℝ)) (p : Jump m r h) :
    prob (conditional L t W p) (empty m q h o) = proposal L t p.2 := by
  funext x
  simp only [conditional,empty,tensor_prob,slots_prob,driftLoad_prob L ht hs ho,
    markLoad_prob,proposal,marks]

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
