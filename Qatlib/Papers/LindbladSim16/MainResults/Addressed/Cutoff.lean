/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Ratio

@[expose] public section

/-!
# An elementary logarithm ratio bound for the low-weight cutoff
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

private theorem cutoff_ratio {a x : ℝ} (ha : 0 < a) (hu : a ≤ 1)
    (hx : 1 < Real.log x) (hp : 0 < x) (hl : x ≤ 1/a) (hr : 1/a ≤ 4*x) :
    (Truncation.slots a : ℝ) ≤ 451*(Real.log x/Real.log (Real.log x)) := by
  let L := Real.log x
  let X := Real.log (32768/a^2)
  have hL : 1 < L := hx
  have hP : 0 < L := zero_lt_one.trans hL
  have ht : 0 < Real.log L := Real.log_pos hL
  have hlo : 2*L ≤ X := by
    have hs : x^2 ≤ 32768/a^2 := by
      refine (pow_le_pow_left₀ hp.le hl 2).trans ?_
      rw [div_pow,one_pow]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    have h := Real.log_le_log (by positivity) hs
    rw [Real.log_pow,Nat.cast_ofNat] at h
    exact h
  have hhi : X ≤ 16*L := by
    have hs : 32768/a^2 ≤ 2^19*x^2 := by
      have h := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ 1/a) hr 2) (by norm_num : (0:ℝ) ≤ 32768)
      convert! h using 1 <;> ring
    have h := Real.log_le_log (by positivity) hs
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
    change _ ≤ 16 * Real.log x
    unfold X
    norm_num at h
    linarith only [h,hx,Real.log_two_lt_d9]
  have hg : 0 < X := by linarith only [hlo,hP]
  have hd : Real.log L/2 ≤ Real.log (1+X/8) := by
    have hs : L ≤ (1+X/8)^2 := by
      nlinarith only [hlo,sq_nonneg (X-8)]
    have h := Real.log_le_log hP hs
    rw [Real.log_pow,Nat.cast_ofNat] at h
    linarith only [h]
  have h₁ : X / Real.log (1+X/8) ≤ 32*(L/Real.log L) := by
    refine (div_le_div₀ (by positivity) hhi (by positivity) hd).trans_eq ?_
    ring
  have h₂ : 1 ≤ L / Real.log L := (one_le_div ht).mpr
    ((Real.log_le_sub_one_of_pos hP).trans (sub_le_self _ zero_le_one))
  have hc : (Truncation.slots a : ℝ) ≤ 11*(8+1+X/Real.log (1+X/8)) :=
    Truncation.slots_size ha hu
  change _ ≤ 451 * (L/Real.log L)
  linarith only [hc,h₁,h₂]

theorem slot_bound (ht : 1 ≤ t*s) (he : 0 < ε) (hu : ε ≤ 1)
    (hx : 1 < Real.log (t*s/ε)) :
    let a := Truncation.allowance (segments s t) ε
    (Truncation.slots a : ℝ) ≤
      451*(Real.log (t*s/ε)/Real.log (Real.log (t*s/ε))) :=
  cutoff_ratio (Truncation.allowance_pos (segments_pos _ _) he)
    (Truncation.allowance_one (segments_pos _ _) he) hx
    (div_pos (zero_lt_one.trans_le ht) he) (ratio_bounds ht he hu).1
    (ratio_bounds ht he hu).2

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
