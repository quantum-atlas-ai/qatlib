/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact weighted sums for the spin-coherent state

The diagonal expectations in Eqs. (22) and (24) of
arXiv:quant-ph/0201031v1 involve the first three factorial moments of
a binomial distribution. The identities here hold at finite n.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent

open Finset

/-- Weight layer of a product of identical bits of bias p. -/
def mass (n : ℕ) (p : ℝ) (w : ℕ) :=
  (Nat.choose n w : ℝ) * p^w * (1-p)^(n-w)

/-- The layer probabilities add to one. -/
theorem total (n : ℕ) (p : ℝ) : ∑ w ∈ range (n+1), mass n p w = 1 := by
  calc
    _ = (p+(1-p))^n := by
      rw [add_pow]
      exact sum_congr rfl fun i _ => by unfold mass; ring
    _ = 1 := by simp

private theorem shift (n : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    (∑ w ∈ range (n+1+1), mass (n+1) p w * (w*f w)) =
      ((n:ℝ)+1)*p * ∑ w ∈ range (n+1), mass n p w * f (w+1) := by
  rw [sum_range_succ',Nat.cast_zero,zero_mul,mul_zero,add_zero,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have hc := congrArg (fun j : ℕ => (j:ℝ)) (Nat.add_one_mul_choose_eq n w)
  push_cast at hc
  rw [mass,mass,Nat.cast_succ,Nat.succ_sub_succ_eq_sub,pow_succ]
  calc
    _ = ((Nat.choose (n+1) (w+1):ℝ) * (w+1:ℝ)) *
      (p^w * p * (1-p)^(n-w) * f (w+1)) := by ring
    _ = _ := by rw [← hc]; ring

/-- Exact first moment of the Hamming weight. -/
theorem first (n : ℕ) (p : ℝ) :
    ∑ w ∈ range (n+1), mass n p w * w = (n:ℝ)*p := by
  cases n with
  | zero => simp
  | succ n => simpa only [mul_one,total,Nat.cast_succ] using shift n p (fun _ => 1)

/-- Exact second falling factorial. -/
theorem second (n : ℕ) (p : ℝ) :
    ∑ w ∈ range (n+1), mass n p w * (w*((w:ℝ)-1)) =
      (n:ℝ)*((n:ℝ)-1)*p^2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [shift n p (fun x => x-1)]
    simp only [Nat.cast_succ,add_sub_cancel_right,first]
    ring

/-- Exact third falling factorial. -/
theorem third (n : ℕ) (p : ℝ) :
    ∑ w ∈ range (n+1), mass n p w * (w*(((w:ℝ)-1)*((w:ℝ)-2))) =
      (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*p^3 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [shift n p (fun x => (x-1)*(x-2))]
    simp only [Nat.cast_succ,add_sub_cancel_right,show ∀ x : ℝ, x+1-2 = x-1 by intro x; ring,
      second]
    ring

/-- The three-body expectation includes a correction for sampling
distinct positions, exactly the factor n(n−1)(n−2). -/
theorem cost_average (n q : ℕ) (p : ℝ) :
    ∑ w ∈ range (n+1), mass n p w * cost13 q n w =
      (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)/8 * gSym q p := by
  let a := (q:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)/2
  let b := (1-2*(q:ℝ))*((n:ℝ)-2)/2
  let c := (3*(q:ℝ)-2)/6
  have he (w : ℕ) : mass n p w * cost13 q n w =
      a * (mass n p w * w) +
      b * (mass n p w * (w*((w:ℝ)-1))) +
      c * (mass n p w * (w*(((w:ℝ)-1)*((w:ℝ)-2)))) := by
    unfold a b c cost13
    ring
  simp only [he,sum_add_distrib,← mul_sum,first,second,third]
  unfold a b c gSym
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent
