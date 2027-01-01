/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Equation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The even and odd normalized solutions
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}


variable {a b σ : ℝ}

/-- The coefficient recurrence respects the parity of its
initial data. -/
theorem terms_parity (d : ℕ) (ha : a = σ*a) (hb : -b = σ*b) (n : ℕ) :
    terms d a b n * (-1:ℝ)^n = σ*terms d a b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [terms,pow_zero,mul_one]; exact ha
    | 1 => rw [terms,pow_one,mul_neg_one]; exact hb
    | n+2 =>
      have hh : shifted d (terms d a b) n * (-1:ℝ)^n = σ*shifted d (terms d a b) n := by
        unfold shifted
        split
        · rename_i h
          have he : (-1:ℝ)^n = (-1:ℝ)^(n-2*d) := by
            calc
              _ = (-1:ℝ)^((n-2*d)+(2*d)) := by rw [Nat.sub_add_cancel h]
              _ = _ := by rw [pow_add,pow_mul]; norm_num
          rw [he]
          exact ih _ (by omega)
        simp
      rw [step,pow_add,show (-1:ℝ)^2 = 1 by norm_num,mul_one,div_mul_eq_mul_div,
        add_mul,ih n (by omega),hh,← mul_add,mul_div_assoc]

/-- Reflection identity for the entire solution. -/
theorem reflected (d : ℕ) (ha : a = σ*a) (hb : -b = σ*b) (x : ℝ) :
    solution d a b (-x) = σ * solution d a b x := by
  unfold solution value
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [show -x = (-1:ℝ)*x by simp,mul_pow,← mul_assoc,terms_parity d ha hb,mul_assoc]

/-- The first solution is even, normalized to one at zero. -/
def primary (d : ℕ) := solution d 1 0

/-- The second solution is odd, with derivative one at zero. -/
def secondary (d : ℕ) := solution d 0 1

/-- Reflection of the first solution. -/
theorem primary_neg (d : ℕ) (x : ℝ) : primary d (-x) = primary d x := by
  simpa only [primary,one_mul] using
    (reflected (a:=1) (b:=0) (σ:=1) d (by norm_num) (by norm_num) x)

/-- Reflection of the second solution. -/
theorem secondary_neg (d : ℕ) (x : ℝ) : secondary d (-x) = -secondary d x := by
  simpa only [secondary,neg_one_mul] using
    (reflected (a:=0) (b:=1) (σ:= -1) d (by norm_num) (by norm_num) x)

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
