/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Packing.Test
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Balanced evaluation of a carry-free integer encoding
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Packing

open Finset
open Qatlib.Papers.OrderedInsert99.MainResults.Circle


variable {n d : ℕ}

/-- An interval of length `2^d` has two halves whose base encodings can
be evaluated separately. This keeps the recursion depth logarithmic. -/
def block (B : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0,i => f i
  | d+1,i => block B f d i + block B f d (i+2^d) * ↑(B^(2^d))

/-- A block reads precisely the specified consecutive coefficients. -/
theorem block_eq (B : ℕ) (f : ℕ → ℤ) (d i : ℕ) :
    block B f d i = ∑ j ∈ range (2^d), f (i+j) * (B:ℤ)^j := by
  induction d generalizing i with
  | zero => simp [block]
  | succ d ih =>
    rw [block,ih,ih,pow_succ,mul_two,sum_range_add,sum_mul,Nat.cast_pow]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.add_assoc, pow_add]
    ring

/-- Pad a vector with zeros before using the balanced evaluator. -/
def binary (B n d : ℕ) (f : ℕ → ℤ) : ℤ :=
  block B (fun i => if i < n then f i else 0) d 0

/-- The chosen depth does not affect the result once the vector fits. -/
theorem binary_eq (B : ℕ) (f : ℕ → ℤ) (h : n ≤ 2^d) :
    binary B n d f = encode B f n := by
  rw [binary,block_eq,value]
  simp only [zero_add]
  rw [← sum_subset (range_mono h) (f := fun i =>
    (if i < n then f i else 0) * (B:ℤ)^i) (by
      intro i _ hi
      simp only [mem_range] at hi
      simp [hi])]
  exact sum_congr rfl (fun i hi => by rw [ite_eq_left (mem_range.mp hi)])

/-- Balanced evaluation of both factors and the uniform offset used in
signed-digit extraction. -/
def fastProduct (B n d V : ℕ) (v : ℕ → ℤ) : ℤ :=
  binary B n d (fun i => v (n-1-i)) * binary B n d v +
    binary B (2*n) (d+1) (fun _ => offset n V)

/-- The checked integer is exactly the signed autocorrelation product. -/
theorem fastProduct_eq (B V : ℕ) (v : ℕ → ℤ) (h : n ≤ 2^d) :
    fastProduct B n d V v = packed B n V v := by
  rw [fastProduct,packed,binary_eq _ _ h,binary_eq _ _ h,
    binary_eq _ _ (show 2*n ≤ 2^(d+1) by rw [pow_succ];omega)]

/-- Traverse all indices of a block with the same logarithmic recursion depth. -/
def every (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,i => p i
  | d+1,i => every p d i && every p d (i+2^d)

/-- Successful traversal covers each index in the half-open interval. -/
theorem every_ok {p : ℕ → Bool} {i j : ℕ} (h : every p d i)
    (hl : i ≤ j) (hu : j < i+2^d) : p j := by
  induction d generalizing i with
  | zero =>
    have he : j = i := by rw [pow_zero] at hu;omega
    subst j
    exact h
  | succ d ih =>
    rw [every,Bool.and_eq_true] at h
    rw [pow_succ] at hu
    rcases lt_or_ge j (i+2^d) with he|he
    · exact ih h.1 hl he
    · exact ih h.2 he (by omega)

end Qatlib.Papers.OrderedSearch06.MainResults.Packing
