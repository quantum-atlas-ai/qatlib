/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth.Digits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Quasi-polynomial arithmetic with arbitrary positive sweep counts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth

open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.SupportSearch (depth)
open Qatlib.Papers.QImagTime19.MainResults.ClusterData (cost differenceCost)
open Qatlib.Papers.QImagTime19.MainResults.WindowWork
  (vectorCost quadraticCost wordCost tableCost matrixCost)

variable {N n m k q r d l t : ℕ} {C ε : ℝ}

open Qatlib.Papers.QImagTime19.MainResults.WindowResult (level)
open Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost (curve sites side)

/-- Include the cost of propagating through a variable number of rounds. -/
def exponent (C ε : ℝ) (k d c : ℕ) := 1 + Real.log 2 * c * scale C ε k d

theorem envelope (hC : 0 < C) (hε : 0 < ε) (hd : 1 ≤ d) (hn : 0 < n)
    (hm : 0 < m) (N k a b c : ℕ) :
    let L := n*m
    let q := sites N k d n m C (ε/2)
    let l := level L ε + 1
    (↑(L * ((a+b*n)*2^(c*(q+l))) : ℕ) : ℝ) ≤
      (↑(a+b:ℕ):ℝ) * curve (exponent C ε k d c) d L := by
  intro L q l
  let z := (1 + Real.log L)^d
  have hL : 0 < L := Nat.mul_pos hn hm
  have hp : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hz : Real.log L ≤ z := by
    refine le_trans (le_add_of_nonneg_left zero_le_one) ?_
    exact le_self_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hp)) (Nat.ne_of_gt hd)
  have hx : (2:ℝ)^(c*(q+l)) ≤ Real.exp (Real.log 2 * c * scale C ε k d * z) := by
    rw [←Real.exp_log (by norm_num : (0:ℝ) < 2),←Real.exp_nat_mul,Real.exp_le_exp,
      Nat.cast_mul,Real.log_exp]
    have h := mul_le_mul_of_nonneg_left (size hC hε hd hn hm N k)
      (mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (Nat.cast_nonneg c))
    change _ ≤ Real.log 2 * c * scale C ε k d * z
    change Real.log 2 * c * (↑(q+l:ℕ):ℝ) ≤ Real.log 2 * c * (scale C ε k d * z) at h
    linarith only [h]
  have hw : ((a+b*n:ℕ):ℝ) ≤ (↑(a+b:ℕ):ℝ) * Real.exp z := by
    have hn' : n ≤ L := Nat.le_mul_of_pos_right n hm
    have hab : a+b*n ≤ (a+b)*L := by
      rw [add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hL) (Nat.mul_le_mul_left b hn')
    have he : (L:ℝ) ≤ Real.exp z := (Real.log_le_iff_le_exp (by positivity)).mp hz
    refine (Nat.cast_le.mpr hab).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  rw [Nat.cast_mul,Nat.cast_mul (m := a+b*n),Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hw hx (by positivity) (by positivity))
    (Nat.cast_nonneg L)).trans_eq ?_
  rw [curve,exponent,add_mul,one_mul,Real.exp_add]
  unfold z
  ring

end Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth
