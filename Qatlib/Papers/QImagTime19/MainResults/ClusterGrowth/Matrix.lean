/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterData.Acquire
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An exponential bound on dense matrix arithmetic in the retained sites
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

private theorem diagonal (t n r : ℕ) :
    matrixCost t t n r =
      6*t*2^t + 8*(n*r)*t*(2^t)^2 + 25*(2^t)^2 + 9*2^t +
      12*t*(2^t)^4 + 16*(2^t)^4 + 9*(2^t)^3 + t := by
  unfold matrixCost tableCost wordCost quadraticCost vectorCost
  have h : (4:ℕ)^t = (2^t)^2 := by rw [← pow_mul,mul_comm t,pow_mul]; rfl
  rw [h]
  ring

private theorem polynomial (z n r : ℕ) (hz : 1 ≤ z) :
    6*z*z + 8*(n*r)*z*z^2 + 25*z^2 + 9*z + 12*z*z^4 + 16*z^4 + 9*z^3 + z ≤
      (78 + 8*n*r)*z^5 := by
  have h₁ : z ≤ z^5 := le_self_pow₀ hz (by decide)
  have h₂ : z^2 ≤ z^5 := Nat.pow_le_pow_right hz (by decide)
  have h₃ : z^3 ≤ z^5 := Nat.pow_le_pow_right hz (by decide)
  have h₄ : z^4 ≤ z^5 := Nat.pow_le_pow_right hz (by decide)
  linarith only [h₁,h₂,h₃,h₄,Nat.mul_le_mul_left (8*n*r) h₃]

theorem matrix (hq : q ≤ t) (n r : ℕ) :
    matrixCost t q n r ≤ (78 + 8*n*r) * (2^t)^5 := by
  refine (WindowWork.matrix_mono (le_refl t) hq n r).trans ?_
  rw [diagonal]
  refine le_trans ?_ (polynomial (2^t) n r (Nat.one_le_pow _ _ (by decide)))
  have h := (Nat.lt_two_pow_self (n:=t)).le
  gcongr

end Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth
