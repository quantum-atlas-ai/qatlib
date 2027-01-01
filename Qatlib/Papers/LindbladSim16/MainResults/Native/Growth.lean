/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Simulation

@[expose] public section

/-!
# Polynomial bounds for the cost of the uncompressed physical circuit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Native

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


/-- A polynomial in system width and number of joint labels. -/
def overhead (n a : ℕ) := (a+3)+3*polynomial n a+4*denseCost 1+512

theorem work_bound (a k r : ℕ) :
    workspace a k r ≤ k*(r+1)*(a+3) := by
  rw [workspace,mul_assoc]
  apply Nat.mul_le_mul_left
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left r (width_bound a)) 1).trans ?_
  nlinarith

theorem gate_bound (n a k r : ℕ) :
    gates n a k r ≤ k*(r+1)^2*overhead n a := by
  have hr : r ≤ (r+1)^2 := by nlinarith
  have h₁ : 1 ≤ (r+1)^2 := by nlinarith
  have hs := Nat.mul_le_mul hr (row_bound n a)
  have hd := Nat.mul_le_mul_right (denseCost 1) h₁
  have hw : r*width a + 1 ≤ (r+1)^2*(a+3) := by
    have h := Nat.mul_le_mul hr (width_bound a)
    nlinarith
  rw [gates,workspace,←mul_add,mul_assoc k,fullCost,overhead]
  exact Nat.mul_le_mul_left k (by linarith only [hs,hd,hw])

theorem segment_count {s t : ℝ} (ht : 1 ≤ t*s) :
    (segments s t : ℝ) ≤ 4*(t*s) := by
  have hh : 0 < t*s := zero_lt_one.trans_le ht
  have he : t*s/Real.log 2 ≤ 2*(t*s) := by
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith only [mul_le_mul_of_nonneg_left
      (show 1/2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]) hh.le]
  rw [segments,Nat.cast_succ]
  linarith only [Nat.ceil_lt_add_one (div_nonneg hh.le (Real.log_pos one_lt_two).le),he,ht]

theorem repetition_count {s t ε : ℝ} (ht : 1 ≤ t*s) (he : 0 < ε)
    (hx : 1 ≤ t*s/ε) :
    (repetitions (segments s t) ε : ℝ)+1 ≤ 23*(t*s/ε) := by
  have hk := segment_count ht
  have hr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 5))
    he.le
  rw [show 5*(4*(t*s))/ε = 20*(t*s/ε) by ring] at hr
  rw [repetitions,Nat.cast_succ]
  linarith only [hr,hx,Nat.ceil_lt_add_one
    (by positivity : 0 ≤ (5:ℝ)*(segments s t)/ε)]

end Qatlib.Papers.LindbladSim16.MainResults.Native
