/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Gaps

@[expose] public section

/-!
# Length of the trailing bypass run

Reconstructing Eq. (106) consumes the active labels and their preceding
gaps. Subtracting the absolute positions instead can yield a negative
number of trailing slots.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Corrections

/-- First index after the preceding h occupied positions. -/
def cursor (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => p i + 1

/-- Bypass symbols immediately preceding position p i. -/
def gap (p : ℕ → ℕ) (i : ℕ) := p i - cursor p i

theorem cursor_sum (p : ℕ → ℕ) (hp : StrictMono p) (h : ℕ) :
    cursor p h = h + ∑ i ∈ Finset.range h, gap p i := by
  induction h with
  | zero => simp [cursor]
  | succ h ih =>
    have hh : cursor p h ≤ p h := by
      cases h with
      | zero => exact Nat.zero_le _
      | succ k => exact hp (Nat.lt_succ_self k)
    rw [cursor,Finset.sum_range_succ,show gap p h = p h - cursor p h from rfl]
    omega

/-- The proper suffix length is n−h−∑g. -/
theorem suffix_length (p : ℕ → ℕ) (hp : StrictMono p) {n h : ℕ} (hfit : cursor p h ≤ n) :
    h + (∑ i ∈ Finset.range h, gap p i) + (n-h-∑ i ∈ Finset.range h, gap p i) = n := by
  rw [cursor_sum p hp h] at hfit
  omega

/-- For five slots and positions 1 and 3 the correct suffix is one
slot. The displayed exponent using the positions instead gives −1. -/
theorem printed_suffix_false :
    let p := fun i : ℕ => 2*i+1
    cursor p 2 ≤ 5 ∧ 5-2-(∑ i ∈ Finset.range 2, gap p i) = 1 ∧
      (5 : ℤ)-2-(∑ i ∈ Finset.range 2, (p i : ℤ)) = -1 := by
  decide

end Qatlib.Papers.LindbladSim16.MainResults.Corrections
