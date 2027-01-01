/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WalkConvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Integer generating functions for return counts

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- The coefficient of x^k is (m!)²/(k!)² through degree m. -/
def walkCoefficient (m k : ℕ) := m.factorial^2 / k.factorial^2

/-- Normalizing by a common factorial clears the denominators exactly. -/
theorem walkCoefficient_mul {m k : ℕ} (hk : k ≤ m) :
    walkCoefficient m k * k.factorial^2 = m.factorial^2 := by
  rw [walkCoefficient,mul_comm]
  exact Nat.mul_div_cancel' (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hk) _)

/-- Choosing paired steps on the added axis splits the full factorial. -/
theorem return_factorial {k j : ℕ} (hj : j ≤ k) :
    (2*k).factorial =
      (2*k).choose (2*j) * j.centralBinom * j.factorial^2 * (2*(k-j)).factorial := by
  have ha := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left 2 hj)
  have hb := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2*j by omega)
  rw [show 2*j-j=j by omega] at hb
  rw [← ha,← Nat.mul_sub,← hb,Nat.centralBinom_eq_two_mul_choose]
  ring

/-- Coefficients of the dth power of the scaled generating polynomial
are exactly the return counts after removing the common factorial scale. -/
theorem walkConvolution_count (d : ℕ) {m k : ℕ} (hk : k ≤ m) :
    walkConvolution (walkCoefficient m) d k * (2*k).factorial =
      returnWays d k * (m.factorial^2)^d := by
  induction d generalizing k with
  | zero =>
    rw [walkConvolution,returnWays]
    split
    · subst k; simp
    · simp
  | succ d ih =>
    rw [walkConvolution,returnWays,sum_mul,sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hl := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [return_factorial hl,pow_succ']
    calc
      _ = (2*k).choose (2*j) * j.centralBinom * (walkCoefficient m j * j.factorial^2) *
        (walkConvolution (walkCoefficient m) d (k-j) * (2*(k-j)).factorial) := by ring
      _ = _ := by
        rw [walkCoefficient_mul (hl.trans hk),ih (show k-j ≤ m by omega)]
        ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
