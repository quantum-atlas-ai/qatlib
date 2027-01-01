/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.InputCost.Count
public import Qatlib.Papers.QImagTime19.MainResults.Resource.KnownCost
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complete real arithmetic and native execution envelopes for global and local targets
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.InputCost

open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth (slope exponent)
open Qatlib.Papers.QImagTime19.MainResults.ClusterNative (price)
open Qatlib.Papers.QImagTime19.MainResults.JacobiSolver (charge)
open Qatlib.Papers.QImagTime19.MainResults.WindowResult (level)
open Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost (curve sites side)
open Qatlib.Papers.QImagTime19.MainResults.FilterTaylor (termCost)
open Qatlib.Papers.QImagTime19.MainResults.TaylorData (bits)

variable {N n m k q r d l t : ℕ} {C ε : ℝ}

/-- Independent of N, m and the sweep count n. -/
def multiplier (k r : ℕ) : ℝ := ↑(fixed k r + variablePart k r : ℕ)

/-- The stated log-power form with finite input exponentiation. -/
theorem quasi (hC : 0 < C) (hε : 0 < ε) (hd : 1 ≤ d) (hn : 0 < n)
    (hm : 0 < m) (N k r : ℕ) :
    let q := sites N k d n m C (ε/2)
    let l := level (n*m) ε + 5
    (count q k l n m r : ℝ) ≤ multiplier k r * curve (exponent C ε k d (slope k r)) d (n*m) := by
  intro q l
  exact (Nat.cast_le.mpr (all hn q k (level (n*m) ε+1) m r)).trans
    (ClusterGrowth.envelope hC hε hd hn hm N k (fixed k r) (variablePart k r) (slope k r))

theorem line (hC : 0 < C) (hε : 0 < ε) (hn : 0 < n) (hm : 0 < m) (N k r : ℕ) :
    let q := sites N k 1 n m C (ε/2)
    let l := level (n*m) ε + 5
    let a := exponent C ε k 1 (slope k r)
    (count q k l n m r : ℝ) ≤ multiplier k r * Real.exp a * (↑(n*m:ℕ) : ℝ)^(⌈a⌉₊+1) := by
  intro q l a
  rw [mul_assoc (multiplier k r)]
  exact (quasi hC hε (d:=1) le_rfl hn hm N k r).trans
    (mul_le_mul_of_nonneg_left (Resource.GrowthClass.line a (Nat.mul_pos hn hm))
      (Nat.cast_nonneg _))

/-- At fixed sweep count, accuracy and local geometry, the complete
charge for approximating small marginals is linear in the site count. -/
theorem linear {F : Fin m → Finset (Fin N)}
    (he : ∀ i, (F i).Nonempty) (hr : LayerColoring.Incidence F r) (q k l n : ℕ) :
    count q k l n m r ≤ N * count q k l n r r := by
  have hm := Resource.KnownCost.term_count he hr
  unfold count
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ hm)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hm))).trans_eq ?_
  ring

end Qatlib.Papers.QImagTime19.MainResults.InputCost
