/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.TaylorData.Acquire
public import Qatlib.Papers.QImagTime19.MainResults.JacobiResult.Global
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Cost of the initial polynomial filter table at the chosen global precision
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

/-- Fixed multiplier in the charge for a single matrix exponential. -/
def coefficient (k r : ℕ) := termCost (2^k) (40+5*slope k r)

theorem degree (q k r l : ℕ) :
    bits q k r (l+4) + 1 ≤ (40+5*slope k r)*2^(q+l) := by
  have hm := ClusterGrowth.width q k r (l+4)
  have ha : q+l+1 ≤ 2^(q+l) := Nat.lt_two_pow_self
  have hc := Nat.mul_le_mul_left (5*slope k r) ha
  unfold bits
  unfold SupportSearch.depth at *
  have hv := Nat.zero_le (q * slope k r)
  have hu := Nat.zero_le (l * slope k r)
  linarith only [ha,hc,hv,hu,hm,Nat.zero_le (slope k r),Nat.zero_le k,Nat.zero_le q,Nat.zero_le l,
    Nat.zero_le (l*k),Nat.zero_le (q*k)]

theorem term_bound (q k r l : ℕ) :
    termCost (2^k) (bits q k r (l+4)) ≤ coefficient k r*2^(q+l) := by
  let Z := 2^(q+l)
  let A := 8*(2^k)^3 + 1 + 4*(2^k)^2
  let D := 1 + 2*(2^k)^2
  have hh := Nat.mul_le_mul_right A (degree q k r l)
  have he : D ≤ D*Z := Nat.le_mul_of_pos_right _ (by unfold Z; positivity)
  change D+(bits q k r (l+4)+1)*A ≤ (D+(40+5*slope k r+1)*A)*Z
  change _ ≤ (40+5*slope k r)*Z*A at hh
  linarith only [he,hh,Nat.zero_le (A*Z)]

end Qatlib.Papers.QImagTime19.MainResults.InputCost
