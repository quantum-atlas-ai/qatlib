/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Test

@[expose] public section

/-!
# Reading bounded signed-data sums after a nonnegative offset
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Packing

open Finset
open Qatlib.Papers.OrderedInsert99.MainResults.Circle

variable {n j B : ℕ}

/-- Integer evaluation of an array at the natural base B. -/
def encode (B : ℕ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => encode B f n + f n * ↑(B^n)

/-- One base-B digit of an integer, starting from digit zero. -/
def digit (B : ℕ) (x : ℤ) (j : ℕ) : ℤ := x / ↑(B^j) % B

/-- The efficient recursive evaluator agrees with the formal finite sum. -/
theorem value (B : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    encode B f n = ∑ i ∈ range n, f i * (B:ℤ)^i := by
  induction n with
  | zero => simp [encode]
  | succ n ih => rw [encode,ih,Nat.cast_pow,sum_range_succ]

/-- Isolate the leading digit and advance to the tail. -/
theorem peel (B : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    encode B f (n+1) = f 0 + B * encode B (fun j => f (j+1)) n := by
  rw [value,value,sum_range_succ',mul_sum,add_comm]
  simp only [pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- A digit is recovered exactly when none of the nonnegative coefficients
can carry into the next place. -/
theorem recover (f : ℕ → ℤ) (hf : ∀ i < n, 0 ≤ f i ∧ f i < B) (hj : j < n) :
    digit B (encode B f n) j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl,hu⟩ := hf 0 (by omega)
    rw [peel,digit]
    cases j with
    | zero =>
      rw [pow_zero,Nat.cast_one,Int.ediv_one,Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt hl hu]
    | succ j =>
      have hb := hl.trans_lt hu
      rw [pow_succ',Nat.cast_mul,← Int.ediv_ediv_of_nonneg hb.le,
        Int.add_mul_ediv_left _ _ hb.ne',Int.ediv_eq_zero_of_lt hl hu,zero_add]
      exact ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega)) (by omega)

end Qatlib.Papers.OrderedSearch06.MainResults.Packing
