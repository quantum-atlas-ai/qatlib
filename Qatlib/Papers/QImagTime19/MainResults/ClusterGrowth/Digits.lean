/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth.Size
public import Qatlib.Papers.QImagTime19.MainResults.WindowResult.Global
public import Qatlib.Papers.QImagTime19.MainResults.Resource.GrowthClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Joint logarithmic size of a global pulse and its precision budget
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

/-- Include one spare accuracy bit for a finite-precision local optimizer. -/
def digits (ε : ℝ) := (5 + 2 * max 0 (Real.log (2/ε))) / Real.log 2 + 2

theorem digits_pos (ε : ℝ) : 0 < digits ε := by
  have hu : 0 ≤ max 0 (Real.log (2/ε)) := le_max_left _ _
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold digits
  positivity

theorem level_bound {L : ℕ} (hL : 0 < L) (hε : 0 < ε) :
    ((level L ε + 1 : ℕ):ℝ) ≤ digits ε * (1 + Real.log L) := by
  let u := max 0 (Real.log (2/ε))
  let z := Real.log L
  let c := (5+2*u)/Real.log 2
  have hu : 0 ≤ u := le_max_left _ _
  have hz : 0 ≤ z := Real.log_nonneg (by exact_mod_cast hL)
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 ≤ c := by unfold c; positivity
  have hx : (3 + 2*Real.log (2*L/ε)) / Real.log 2 ≤ c*(1+z) := by
    rw [show (2*L:ℝ)/ε = 2/ε * L by ring,Real.log_mul (by positivity) (by positivity)]
    unfold c
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hh.le
    have hu' : Real.log (2/ε) ≤ u := le_max_right _ _
    unfold z at *
    linarith only [hu',hz,mul_nonneg hu hz]
  have he : (level L ε : ℝ) ≤ c*(1+z)+1 :=
    (Nat.cast_le.mpr (Nat.ceil_le_ceil hx)).trans (Nat.ceil_lt_add_one (by positivity)).le
  rw [Nat.cast_add,Nat.cast_one]
  change _ ≤ (c+2)*(1+z)
  linarith only [he,hz]

/-- Coefficient of the polylogarithmic exponent. -/
def scale (C ε : ℝ) (k d : ℕ) := k * side C (ε/2)^d + digits ε

theorem size (hC : 0 < C) (hε : 0 < ε) (hd : 1 ≤ d) (hn : 0 < n) (hm : 0 < m)
    (N k : ℕ) :
    let q := sites N k d n m C (ε/2)
    let l := level (n*m) ε + 1
    (↑(q+l:ℕ) : ℝ) ≤ scale C ε k d * (1 + Real.log (↑(n*m:ℕ)))^d := by
  intro q l
  have hL := Nat.mul_pos hn hm
  have hz : 1 ≤ 1 + Real.log (↑(n*m:ℕ)) :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hL))
  rw [Nat.cast_add,scale,add_mul]
  exact add_le_add (Resource.GlobalCost.supports N k d hC (half_pos hε) hn hm).2
    ((level_bound hL hε).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hz (Nat.ne_of_gt hd)) (digits_pos ε).le))

end Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth
