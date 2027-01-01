/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Packing.Convolution
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Controlling carries with an explicit bound on the factor entries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Packing

open Finset
open Qatlib.Papers.OrderedInsert99.MainResults.Circle

variable {n j B : ℕ}

/-- The uniform shift that makes every autocorrelation nonnegative. -/
def offset (n V : ℕ) : ℤ := n * (V:ℤ)^2

/-- The same absolute bound applies at every displacement. -/
theorem bound (v : ℕ → ℤ) (V : ℕ) (hv : ∀ i < n, |v i| ≤ V) (j : ℕ) :
    |corr n v j| ≤ offset n V := by
  rw [corr,sum_accum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (n-j), (V:ℤ)^2 := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      rw [abs_mul,sq]
      exact mul_le_mul (hv i (by omega)) (hv _ (by omega)) (abs_nonneg _) (by positivity)
    _ = (↑(n-j:ℕ):ℤ)*(V:ℤ)^2 := by simp
    _ ≤ offset n V := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)

/-- The shift of each digit can be added in one integer operation. -/
theorem shift (B n : ℕ) (f : ℕ → ℤ) (s : ℤ) :
    encode B f n + encode B (fun _ => s) n = encode B (fun j => f j+s) n := by
  simp only [value,add_mul,Finset.sum_add_distrib]

/-- An exact integer product with aligned nonnegative digits. -/
def packed (B n V : ℕ) (v : ℕ → ℤ) : ℤ :=
  encode B (fun i => v (n-1-i)) n * encode B v n +
    encode B (fun _ => offset n V) (2*n)

/-- Read one correlation at displacement j from a common integer. -/
def entry (B n V : ℕ) (x : ℤ) (j : ℕ) : ℤ :=
  digit B x (n-1+j) - offset n V

/-- No carry or sign convention error is possible at the chosen base. -/
theorem entry_eq (v : ℕ → ℤ) (V : ℕ) (hv : ∀ i < n, |v i| ≤ V)
    (hb : 2 * offset n V < B) (hj : j < n) :
    entry B n V (packed B n V v) j = corr n v j := by
  rw [packed,multiply,shift,entry,recover]
  · rw [show lag n (n-1+j) = j by unfold lag;omega,add_sub_cancel_right]
  · intro i _
    have h := abs_le.mp (bound v V hv (lag n i))
    omega
  · omega

end Qatlib.Papers.OrderedSearch06.MainResults.Packing
