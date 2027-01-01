/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth.Matrix
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Single exponential dependence on the output size and the precision exponent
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

/-- Constant per retained site or accuracy bit at fixed locality and incidence. -/
def slope (k r : ℕ) := 6 + 5*k + (k+1)*r

theorem width (q k r l : ℕ) :
    depth q k r l + (q+l) + (q+(q+l)*k)*5 ≤ slope k r*(q+l) := by
  unfold depth slope
  linarith only [Nat.zero_le (l*r),Nat.zero_le l]

theorem small (q k r l : ℕ) : q*5 ≤ slope k r*(q+l) :=
  le_trans (by omega : q*5 ≤ depth q k r l + (q+l) + (q+(q+l)*k)*5) (width q k r l)

private theorem combine (u z a b : ℕ) (hu : u ≤ z) (ha : 1 ≤ a) :
    a * ((78 + b)*z + 8*u) + 8*u ≤ a * ((94 + b)*z) := by
  have h := Nat.mul_le_mul_left u ha
  linarith only [h,Nat.mul_le_mul_left a hu]

/-- All signed subproblems are charged, even when different branches
request the same partial Hamiltonian. -/
theorem single (q k l n r : ℕ) :
    cost q k l n r ≤ (94 + 8*n*r)*2^(slope k r*(q+l)) := by
  let t := q+(q+l)*k
  have ht : q ≤ t := Nat.le_add_right _ _
  have h : (2^q)^2 ≤ (2^t)^5 := by
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hm := matrix ht n r
  have hz := combine _ _ _ (8*n*r) h (Nat.one_le_pow (q+l) 2 (by decide))
  have hd : differenceCost q k l n r + 8*(2^q)^2 ≤ 2^(q+l) * ((94 + 8*n*r)*(2^t)^5) := by
    unfold differenceCost
    refine le_trans ?_ hz
    gcongr
  refine (Nat.mul_le_mul_left (2^depth q k r l) hd).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left (94+8*n*r) (Nat.pow_le_pow_right
    (by decide : 1 ≤ 2) (width q k r l)))
  conv_rhs => rw [pow_add, pow_add, pow_mul]
  unfold t
  exact le_of_eq (by ring)

end Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth
