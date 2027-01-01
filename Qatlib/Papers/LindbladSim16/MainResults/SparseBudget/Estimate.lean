/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Envelope

@[expose] public section

/-!
# Envelope for total oracle and ordinary gate counts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBudget

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank lists device precision factor)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.SparseProgram (steps)
open Qatlib.Papers.LindbladSim16.MainResults.Circuit (segments segments_pos)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance iterations slots)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
  (length scale accuracy budget area letters storage rejection)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m q l b h u r s : ℕ} {S τ t ε : ℝ}

/-- Total work is linear in regularized scaled time and polynomial
in n, d, m and the logarithm of regularized scaled time over tolerance. -/
theorem estimate (v : Fin D ≃ Reg n) (m d : ℕ) (hS : 0 < S)
    (ht : 0 ≤ t) (he : 0 < ε) :
    let τ := t*S
    let r := radius n d m τ ε
    let l := precision n m τ ε
    let Q := device v m d S l
    let q := count d n l
    let a := budget (horizon d n m τ) (ε/2)
    let b := depth a
    let h := slots a
    let k := Detector.price m q b h
    let s := steps v m d l hS t
    (SparseProgram.cost Q n m q b h k s:ℝ) ≤ scale τ * price r := by
  intro τ r l Q q a b h k s
  have hn : n ≤ r := by unfold r radius; omega
  have hd : d ≤ r := by unfold r radius; omega
  have hm : m ≤ r := by unfold r radius; omega
  have hs : (s:ℝ) ≤ 4*((inflation r r r:ℝ)*scale τ) :=
    (step_bound v m d l hS ht).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (inflation_mono hd hn hm))
        (Ordinary.time_pos τ).le) (by norm_num))
  have hh : SparseProgram.cost Q n m q b h k s ≤ s*segmentCap r :=
    (finite (b:=b) v m d l q s S (le_refl (level h))).trans
      (Nat.mul_le_mul_left _ (envelope d n m τ he))
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (segmentCap r))).trans_eq ?_
  rw [price,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

end Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
