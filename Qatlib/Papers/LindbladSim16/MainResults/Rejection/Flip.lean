/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Conditional.Target

@[expose] public section

/-!
# Exact sign tests on the proposal register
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


open Qatlib.Papers.LindbladSim16.MainResults.Refinement (prob amplitude)
open scoped Classical

variable [Fintype I] [DecidableEq I] {U : Matrix I I ℂ} (z : I) (ok : I → Prop)

/-- A sign flip on all labels satisfying a predicate. -/
def flip (ok : I → Prop) := Native.mark (fun i => decide (ok i))

theorem flip_unitary : flip ok ∈ Matrix.unitaryGroup _ ℂ := by
  apply Native.diagonal_unit
  intro i
  by_cases h : ok i <;> simp [Native.sign,h]

theorem diagonal_entry (V : Matrix I I ℂ) (x y : I) :
    (flip ok * V) x y = (if ok x then -1 else 1) * V x y := by
  rw [flip,Native.mark,Matrix.diagonal_mul]
  simp [Native.sign]

/-- The middle diagonal entry is the signed expectation of the
loaded probabilities. -/
theorem expectation (hu : U ∈ Matrix.unitaryGroup _ ℂ) :
    (Uᴴ * (flip ok * U)) z z = 1-2*↑(∑ i, if ok i then prob U z i else 0) := by
  have hi : (Uᴴ * U) z z = 1 := by rw [show Uᴴ*U=1 from hu.1,Matrix.one_apply_eq]
  rw [←hi,Matrix.mul_apply,Matrix.mul_apply,Complex.ofReal_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply,diagonal_entry]
  by_cases h : ok i
  · rw [ite_eq_left h,ite_eq_left h,prob,←Refinement.amplitude]
    ring
  · simp [h]

theorem centered (V W : Matrix I I ℂ) (x y : I) :
    (V * (flip (fun a => a = z) * W)) x y = (V * W) x y - 2 * V x z * W z y := by
  have h : 2 * V x z * W z y = ∑ i, if i=z then 2 * V x i * W i y else 0 := by simp
  rw [Matrix.mul_apply,Matrix.mul_apply,h,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal_entry]
  by_cases he : i=z <;> simp [he]; ring

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
