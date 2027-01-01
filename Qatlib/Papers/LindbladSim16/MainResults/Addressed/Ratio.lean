/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Width

@[expose] public section

/-!
# Time and precision estimates for the low-weight implementation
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

variable {s t ε : ℝ}

theorem ratio_bounds (ht : 1 ≤ t*s) (he : 0 < ε) (hu : ε ≤ 1) :
    let a := Truncation.allowance (segments s t) ε
    t*s/ε ≤ 1/a ∧ 1/a ≤ 4*(t*s/ε) := by
  intro a
  have hs : t*s ≤ segments s t := (segments_le _ _).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [Real.log_two_lt_d9]))
  have ha : 1/a = segments s t / ε := by
    rw [show a = ε / segments s t by unfold a Truncation.allowance; rw [min_eq_left hu]]
    rw [one_div,inv_div]
  rw [ha,←mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hs he.le,
    div_le_div_of_nonneg_right (segment_count ht) he.le⟩

theorem grid_bound (ht : 1 ≤ t*s) (he : 0 < ε) (hu : ε ≤ 1)
    (hx : 1 < Real.log (t*s/ε)) :
    let r := Truncation.iterations (Truncation.allowance (segments s t) ε)
    (Nat.clog 2 (r+1):ℝ) ≤ 11*Real.log (t*s/ε) := by
  intro r
  let a := Truncation.allowance (segments s t) ε
  have ha : 0 < a := Truncation.allowance_pos (segments_pos _ _) he
  have hp : 0 < t*s/ε := div_pos (zero_lt_one.trans_le ht) he
  have hl : 1 ≤ t*s/ε := by linarith only [Real.log_le_sub_one_of_pos hp,hx]
  have hb : (r:ℝ)+1 ≤ 64*(t*s/ε) := by
    have hr : (r:ℝ) ≤ 10*(1/a)+2 := by
      rw [←mul_div_assoc,mul_one]
      exact Truncation.iterations_size ha
    linarith only [hr,hl,(show 1/a ≤ 4*(t*s/ε) from (ratio_bounds ht he hu).2)]
  have hn : 1 < r+1 := Nat.succ_lt_succ (Truncation.iterations_pos a)
  let k := Nat.clog 2 (r+1)
  have hk : 0 < k := Nat.clog_pos one_lt_two hn
  have hk' : (2:ℝ)^k.pred < (r:ℝ)+1 := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self one_lt_two hn)
  have hd := Real.log_lt_log (by positivity) (hk'.trans_le hb)
  rw [Real.log_pow,Real.log_mul (by norm_num) hp.ne',show (64:ℝ)=2^6 by norm_num,
    Real.log_pow,Nat.cast_ofNat] at hd
  have hh : (k:ℝ) = k.pred+1 := by exact_mod_cast (Nat.succ_pred_eq_of_pos hk).symm
  change (k:ℝ) ≤ _
  have hv : 1 ≤ Real.log (t*s/ε) := hx.le
  have hlb : 6 ≤ k.pred → (k.pred:ℝ) ≤ 6 + 2*Real.log (t*s/ε) := by
    intro hz
    have hz' : (6:ℝ) ≤ k.pred := by exact_mod_cast hz
    linarith only [hd,mul_nonneg (sub_nonneg.mpr hz')
      (show 0 ≤ Real.log 2 - 1/2 by linarith only [Real.log_two_gt_d9])]
  by_cases hz : 6 ≤ k.pred
  · linarith only [hh,hv,hlb hz]
  · have : (k.pred:ℝ) < 6 := by exact_mod_cast (lt_of_not_ge hz)
    linarith only [hh,hv,this]

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
