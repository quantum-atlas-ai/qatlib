/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Storage

@[expose] public section

/-!
# Reverse chronological records and phased products

Both reversals are explicit. The active list is in matrix multiplication
order while independent fresh controls are in application order.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Addressed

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

open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (lookup Small vacant)

variable {c h k : ℕ} {A : Type}

theorem reverse_records (x : Fin h → I) :
    List.ofFn (fun i => x i.rev) = (List.ofFn x).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_reverse,List.getElem_ofFn]
    refine congrArg x (Fin.ext ?_)
    simp [Fin.rev]
    omega

theorem word_list (U : I → Operator D) (x : Fin h → I) :
    word U x = (List.ofFn (fun i => U (x i))).reverse.prod := by
  induction h with
  | zero => simp [word]
  | succ h ih =>
    rw [word,ih,List.ofFn_succ,List.reverse_cons,List.prod_append,List.prod_singleton]

theorem occupied [DecidableEq I] (U : I → Operator D) {z : I} (hz : U z = 1)
    (a : Small z r h) :
    word U (fun i => lookup a i.rev) = word U a.val := by
  rw [word_list,reverse_records (fun i => U (lookup a i)),List.reverse_reverse]
  exact Truncation.lookup_action U hz a

theorem phase_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    coefficientPhase (x*y) = coefficientPhase x * coefficientPhase y := by
  rw [coefficientPhase,ite_eq_right (mul_ne_zero hx hy),coefficientPhase,ite_eq_right hx,
    coefficientPhase,ite_eq_right hy,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

/-- The nonzero coefficient condition is essential for multiplying the
phases because the phase of a zero coefficient is set to one. -/
theorem phase_word (U : I → Operator D) (a : I → ℂ) (x : Fin r → I)
    (ha : ∏ i, a (x i) ≠ 0) :
    word (fun j => coefficientPhase (a j) • U j) x =
      coefficientPhase (∏ i, a (x i)) • word U x := by
  induction r with
  | zero => simp [word,coefficientPhase]
  | succ r ih =>
    rw [Fin.prod_univ_succ] at ha ⊢
    have h₁ := left_ne_zero_of_mul ha
    have h₂ := right_ne_zero_of_mul ha
    rw [word,word,ih _ h₂,Matrix.smul_mul,Matrix.mul_smul,smul_smul,phase_mul h₁ h₂,mul_comm]

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
