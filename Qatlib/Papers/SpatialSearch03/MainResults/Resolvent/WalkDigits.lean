/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WalkFactorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact coefficient extraction for the return-polynomial certificates

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- A factorial expressed using natural recursion for compact kernel reduction. -/
def countScale (n : ℕ) : ℕ := Nat.rec (motive:=fun _ => ℕ) 1 (fun i a => (i+1)*a) n

/-- The reduction-friendly scale is the factorial. -/
theorem countScale_eq (n : ℕ) : countScale n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n+1)*countScale n = _
    rw [ih,Nat.factorial_succ]

/-- A base larger than each coefficient of interest. -/
def returnBase (m d : ℕ) := ((m+1)*countScale m^2)^d + 1

/-- Evaluate the scaled polynomial through its first r terms. -/
def returnPolynomial (m d r : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 0
    (fun k a => a + (countScale m)^2/(countScale k)^2*(returnBase m d)^k) r

/-- Natural iteration gives the same finite polynomial as summation. -/
theorem returnPolynomial_eq (m d r : ℕ) :
    returnPolynomial m d r = walkPack (returnBase m d) r (walkCoefficient m) := by
  induction r with
  | zero => simp [returnPolynomial,walkPack]
  | succ r ih =>
    change returnPolynomial m d r + (countScale m)^2/(countScale r)^2*(returnBase m d)^r = _
    rw [ih,countScale_eq,countScale_eq,walkPack,walkPack,sum_range_succ,walkCoefficient]

/-- The scaled coefficients of every degree k ≤ m fit the packing base. -/
theorem returnBase_bound (d : ℕ) {m k : ℕ} (hk : k ≤ m) :
    walkConvolution (walkCoefficient m) d k < returnBase m d := by
  rw [returnBase,countScale_eq]
  exact Nat.lt_succ_of_le
    (walkConvolution_bound (fun j _ => Nat.div_le_self _ _) d k hk)

/-- Read an individual return count by taking an integer digit. -/
def returnDigit (m d k : ℕ) :=
  ((returnPolynomial m d (m+1))^d / (returnBase m d)^k % returnBase m d) *
    countScale (2*k) / (countScale m)^(2*d)

/-- The integer encoding computes the same count as the exact angular
integral recurrence. -/
theorem returnDigit_eq (d : ℕ) {k m : ℕ} (hk : k ≤ m) :
    returnDigit m d k = returnWays d k := by
  have hb : 0 < returnBase m d := Nat.succ_pos _
  have he := walkPack_digit (walkConvolution (walkCoefficient m) d) hb
    (fun _ hj => returnBase_bound d (hj.trans hk))
    (walkConvolution_prefix _ d _ _ (Nat.succ_le_succ hk))
  rw [returnDigit,returnPolynomial_eq,he,countScale_eq,countScale_eq,
    walkConvolution_count d hk,pow_mul,Nat.mul_div_cancel]
  exact pow_pos (pow_pos (Nat.factorial_pos _) _) _

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
