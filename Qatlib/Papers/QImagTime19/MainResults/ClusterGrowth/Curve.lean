/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth.Combined

@[expose] public section

/-!
# The original log-power in the global resource envelope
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
open Qatlib.Papers.QImagTime19.MainResults.WindowProgram (scalarCost)
open Qatlib.Papers.QImagTime19.MainResults.Resource (gateBudget)

/-- The exponent is a degree-d polynomial in 1+log(nm), including
the charge for obtaining approximate input matrices at every prefix. -/
theorem quasi (hC : 0 < C) (hε : 0 < ε) (hd : 1 ≤ d) (hn : 0 < n)
    (hm : 0 < m) (N k r : ℕ) :
    let L := n*m
    let q := sites N k d n m C (ε/2)
    let l := level L ε + 1
    (↑(L * budget q k l n r : ℕ) : ℝ) ≤
      (↑(880+8*r:ℕ):ℝ) * curve (exponent C ε k d (slope k r)) d L := by
  intro L q l
  exact (Nat.cast_le.mpr (Nat.mul_le_mul_left L (per_step q k r l n))).trans
    (envelope hC hε hd hn hm N k 880 (8*r) (slope k r))

/-- An integer polynomial degree in dimension one, also when the
number of sweeps varies with the system. -/
theorem line (hC : 0 < C) (hε : 0 < ε) (hn : 0 < n) (hm : 0 < m) (N k r : ℕ) :
    let L := n*m
    let q := sites N k 1 n m C (ε/2)
    let l := level L ε + 1
    let a := exponent C ε k 1 (slope k r)
    (↑(L * budget q k l n r : ℕ) : ℝ) ≤
      (↑(880+8*r:ℕ):ℝ) * Real.exp a * (L:ℝ)^(⌈a⌉₊+1) := by
  intro L q l a
  rw [mul_assoc (↑(880+8*r:ℕ):ℝ)]
  exact (quasi hC hε (d:=1) le_rfl hn hm N k r).trans
    (mul_le_mul_of_nonneg_left (Resource.GrowthClass.line a (Nat.mul_pos hn hm))
      (Nat.cast_nonneg _))

end Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth
