/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.InputCost.Terms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bound the cost of input preparation and all chronological updates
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

/-- A common allowance for the initial m polynomial computations and
all nm subsequent updates, including gate synthesis and execution. -/
def count (q k l n m r : ℕ) :=
  m*termCost (2^k) (bits q k r l) + n*m*price q k l n r (charge q l)

/-- A multiplier for the four additional bits after the common
one-bit precision reserve. -/
def factor (k r : ℕ) := 2^(4*slope k r)

def fixed (k r : ℕ) := coefficient k r + 1429*factor k r

def variablePart (k r : ℕ) := 8*r*factor k r

theorem step_bound (q k l n r : ℕ) :
    price q k l n r (charge q l) ≤ (1429+8*r*n) * 2^(slope k r*(q+l)) := by
  have hh := ClusterNative.per_step (JacobiSolver.exponential q l) k r n
  have hs : 5 ≤ slope k r := by unfold ClusterGrowth.slope; omega
  rw [max_eq_left hs] at hh
  exact hh

theorem all (hn : 0 < n) (q k l m r : ℕ) :
    count q k (l+4) n m r ≤ n*m * ((fixed k r + variablePart k r*n) * 2^(slope k r*(q+l))) := by
  have hd : 1 ≤ slope k r := by unfold ClusterGrowth.slope; omega
  have hx : q+l ≤ slope k r*(q+l) := Nat.le_mul_of_pos_left _ hd
  have ht := (term_bound q k r l).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hx))
  have hp : 2^(slope k r*(q+(l+4))) = 2^(slope k r*(q+l))*factor k r := by
    rw [←add_assoc,mul_add,pow_add,mul_comm (slope k r) 4]
    rfl
  have hu := step_bound q k (l+4) n r
  rw [hp] at hu
  unfold count
  refine (Nat.add_le_add (Nat.mul_le_mul (Nat.le_mul_of_pos_left m hn) ht)
    (Nat.mul_le_mul_left _ hu)).trans_eq ?_
  unfold fixed variablePart
  ring

end Qatlib.Papers.QImagTime19.MainResults.InputCost
