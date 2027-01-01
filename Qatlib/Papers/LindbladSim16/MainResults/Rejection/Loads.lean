/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Tensor

@[expose] public section

/-!
# Normalization and unitarity of finite probability loads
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

/-- Prepare the square roots of a nonnegative normalized probability
table. This is used only on individual small alphabets. -/
def load (z : I) (p : I → ℝ) :=
  nonnegativePrepare (fun i => Real.sqrt (p i)) z

theorem load_unitary (z : I) {p : I → ℝ} (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) :
    load z p ∈ Matrix.unitaryGroup _ ℂ := by
  apply nonnegativePrepare_unitary _ _ (fun _ => Real.sqrt_nonneg _)
  simp only [Real.sq_sqrt (hn _),hp]

omit [Fintype I] in
theorem load_prob (z : I) {p : I → ℝ} (hn : ∀ i, 0 ≤ p i) (i : I) :
    prob (load z p) z i = p i := by
  rw [prob,load,nonnegativePrepare_column _ _ (fun _ => Real.sqrt_nonneg _),
    Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hn i)]

theorem category_unitary (z : I) {p : I → ℝ} (hn : ∀ i, 0 ≤ p i) :
    load z (Draw.categorical z p) ∈ Matrix.unitaryGroup _ ℂ :=
  load_unitary z (Draw.categorical_nonneg z hn) (Draw.categorical_total z p)

theorem coin_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (i : Bool) :
    0 ≤ Draw.coin x i := by
  cases i
  · exact sub_nonneg.mpr hx.2
  · exact hx.1

theorem coin_unitary {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    load false (Draw.coin x) ∈ Matrix.unitaryGroup _ ℂ :=
  load_unitary false (coin_nonneg hx) (by rw [Fintype.sum_bool]; simp [Draw.coin])

theorem count_nonneg {F : ℕ → ℝ} {N : ℝ} (hb : Draw.Budget h F N) (i : Fin (h+1)) :
    0 ≤ F i / Draw.total h F := div_nonneg (hb.1 i) hb.2.1.le

theorem count_unitary {F : ℕ → ℝ} {N : ℝ} (hb : Draw.Budget h F N) :
    load (0 : Fin (h+1)) (fun i => F i / Draw.total h F) ∈ Matrix.unitaryGroup _ ℂ :=
  load_unitary _ (count_nonneg hb) hb.normalized

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
