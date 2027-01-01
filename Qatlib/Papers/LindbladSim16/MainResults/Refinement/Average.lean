/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Schedule

@[expose] public section

/-!
# Collecting probabilities of repeated samples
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

/-- Measurement distribution from a column of a preparation. -/
def prob (P : Matrix I I ℂ) (z i : I) := ‖P i z‖^2

/-- Weighted sum of operators, with complex scalar action. -/
def average (w : I → ℝ) (f : I → Operator D) := ∑ i, (w i : ℂ) • f i

/-- Grouping physical samples by their decoded label recovers its
required probability. Multiplicities of the labels may differ. -/
def Groups (w : I → ℝ) (v : J → ℝ) (d : I → J) :=
  ∀ j, (∑ i, if d i = j then w i else 0) = v j

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem average_congr {w : I → ℝ} {f g : I → Operator D}
    (h : ∀ i, w i ≠ 0 → f i = g i) : average w f = average w g := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h₀ : w i = 0
  · simp [h₀]
  · rw [h i h₀]

omit [DecidableEq I] in
theorem Groups.average_eq {w : I → ℝ} {v : J → ℝ} {d : I → J} (h : Groups w v d)
    (f : J → Operator D) :
    average w (fun i => f (d i)) = average v f := by
  unfold Groups at h
  simp only [average,←h,Complex.ofReal_sum,Finset.sum_smul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=J))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [apply_ite Complex.ofReal,ite_smul]

/-- The density contribution of one data operator. -/
def density (M X : Operator D) := M*X*Mᴴ

theorem amplitude (s : ℂ) : star s * s = (‖s‖^2 : ℝ) := by
  rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]

theorem density_smul (s : ℂ) (M X : Operator D) :
    density (s • M) X = ((‖s‖^2 : ℝ) : ℂ) • density M X := by
  rw [density,density,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul,amplitude]

end Qatlib.Papers.LindbladSim16.MainResults.Refinement
