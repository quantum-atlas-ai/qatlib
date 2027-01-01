/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Checking all signed coefficients with one integer mask

Each slot has a leading bit and d lower bits. Adding a bias of 2^d−1
sets the leading bit exactly on positive entries, provided the absolute
values are less than 2^d. The proof treats every entry, including zeros,
without enumerating the slots in a proof term.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

open Finset

/-- A number with digit one in each of n slots of width d+1. -/
def markers (d n : ℕ) : ℕ :=
  ((2^(d+1))^n - 1) / (2^(d+1) - 1)

/-- A sufficient check of simultaneous strict positivity. The packed signed
sum is supplied before adding the common bias. -/
def flags (d n : ℕ) (z : ℤ) : Bool :=
  let m := markers d n
  let test := 2^d * m
  let shifted := (z + ((2^d - 1 : ℕ) * m : ℕ)).toNat
  (shifted &&& test) == test

private theorem marker_sum (d n : ℕ) :
    markers d n = ∑ i ∈ range n, (2^(d+1))^i := by
  have h : 1 < (2:ℕ)^(d+1) := one_lt_pow₀ (by decide) (by omega)
  rw [markers,← geom_sum_mul_of_one_le h.le,Nat.mul_div_cancel _ (by omega)]

private theorem slot_bit (d n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2^(d+1))
    (i : ℕ) (hi : i < n) :
    (∑ j ∈ range n, f j * (2^(d+1))^j).testBit ((d+1)*i + d) = (f i).testBit d := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h : ∑ j ∈ range (n+1), f j * (2^(d+1))^j =
        2^(d+1) * (∑ j ∈ range n, f (j+1) * (2^(d+1))^j) + f 0 := by
      rw [sum_range_succ',pow_zero,mul_one,mul_sum]
      apply congrArg (· + f 0)
      refine sum_congr rfl ?_
      intro j _
      rw [pow_succ,← mul_assoc,mul_comm _ (2^(d+1))]
    rw [h,Nat.testBit_two_pow_mul_add _ (hf 0 (by omega))]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.mul_succ,ite_eq_right (by omega),show (d+1)*i+(d+1)+d-(d+1) = (d+1)*i+d by omega]
      exact ih (fun j => f (j+1)) (fun j hj => hf _ (by omega)) i (by omega)

/-- A successful mask test forces every original signed coefficient to be positive. -/
theorem positive_digits (d n : ℕ) (f : ℕ → ℤ)
    (hf : ∀ i < n, |f i| < (2 : ℤ)^d)
    (h : flags d n (∑ i ∈ range n, f i * ((2 : ℤ)^(d+1))^i) = true) :
    ∀ i < n, 0 < f i := by
  let g := fun i => (f i + ((2:ℤ)^d - 1)).toNat
  have hp : (0:ℤ) < 2^d := by positivity
  have hlo (i : ℕ) (hi : i < n) : 0 ≤ f i + ((2:ℤ)^d - 1) := by
    have ht := (abs_lt.mp (hf i hi)).1
    omega
  have hhi (i : ℕ) (hi : i < n) : g i < 2^(d+1) := by
    have ht := (abs_lt.mp (hf i hi)).2
    unfold g
    rw [pow_succ]
    have hcast : (((2:ℕ)^d : ℕ) : ℤ) = 2^d := by simp
    omega
  have hs : ((∑ i ∈ range n, f i * ((2:ℤ)^(d+1))^i) +
      ((2^d - 1 : ℕ) * markers d n : ℕ)).toNat =
      ∑ i ∈ range n, g i * (2^(d+1))^i := by
    refine (congrArg Int.toNat ?_).trans (Int.toNat_natCast _)
    rw [marker_sum,Nat.cast_mul,Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide)),
      Nat.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib,Nat.cast_sum]
    refine sum_congr rfl ?_
    intro i hi
    rw [Nat.cast_mul,show (g i : ℤ) = _ from Int.toNat_of_nonneg (hlo _ (mem_range.mp hi))]
    push_cast
    rw [add_mul]
  simp only [flags,beq_iff_eq,hs] at h
  intro i hi
  have ht : (2^d * markers d n).testBit ((d+1)*i + d) = true := by
    rw [marker_sum,mul_sum,slot_bit d n (fun _ => 2^d) _ i hi,Nat.testBit_two_pow_self]
    intro j _
    rw [pow_succ]
    have : (0:ℕ) < 2^d := by positivity
    omega
  have hx := congrArg (fun k : ℕ => k.testBit ((d+1)*i+d)) h
  simp only [Nat.testBit_and,ht,slot_bit d n g hhi i hi,Bool.and_true] at hx
  by_contra! hbad
  have hy : g i < 2^d := by
    unfold g
    have hcast : (((2:ℕ)^d : ℕ) : ℤ) = 2^d := by simp
    omega
  rw [Nat.testBit_lt_two_pow hy] at hx
  contradiction

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
