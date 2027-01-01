/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.Bit

@[expose] public section

/-!
# A linear-cost magnitude comparator for natural binary digits
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Boolean

open scoped Classical
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Wires (bits source Net Signals)

variable {I J X : Type} {n k b a c d : ℕ}
variable {A B : Signals I} {p q : I → Bool}

/-- The integer range and its allocated little-endian digits. -/
def Digits (A : Signals I) (b : ℕ) (x : I → ℕ) :=
  (∀ i, x i < 2^b) ∧ ∀ j < b, (fun i => (x i).testBit j) ∈ A

theorem Digits.low {x : I → ℕ} (h : Digits A (b+1) x) :
    Digits A b (fun i => x i % 2^b) := by
  refine ⟨fun i => Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩
  intro j hj
  simp only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
  exact h.2 j (by omega)

theorem high_bit {x : ℕ} (hx : x < 2^(b+1)) :
    x.testBit b = decide (2^b ≤ x) := by
  by_cases h : 2^b ≤ x
  · rw [decide_eq_true h,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hx]
  · rw [decide_eq_false h,Nat.testBit_lt_two_pow (lt_of_not_ge h)]

theorem reduced {x : ℕ} (hx : x < 2^(b+1)) :
    x % 2^b = if 2^b ≤ x then x-2^b else x := by
  rw [pow_succ] at hx
  split
  next h => rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
  next h => exact Nat.mod_eq_of_lt (by omega)

theorem compare_digit {x y : ℕ} (hx : x < 2^(b+1)) (hy : y < 2^(b+1)) :
    (((!x.testBit b) && y.testBit b) ||
      ((x.testBit b == y.testBit b) && decide (x % 2^b ≤ y % 2^b))) = decide (x ≤ y) := by
  rw [high_bit hx,high_bit hy,reduced hx,reduced hy]
  apply Bool.eq_iff_iff.mpr
  by_cases ha : 2^b ≤ x <;> by_cases hb : 2^b ≤ y <;>
    simp [ha,hb] <;> omega

theorem le (hc : Constants A) {x y : I → ℕ}
    (hx : Digits A b x) (hy : Digits A b y) :
    Has A (fun i => decide (x i ≤ y i)) (4*b) := by
  induction b generalizing x y with
  | zero =>
    rw [mul_zero]
    refine (available (hc true)).eq fun i => ?_
    have hh := hx.1 i
    simp only [pow_zero] at hh
    exact (decide_eq_true (by omega)).symm
  | succ b ih =>
    have h₀ := available (hx.2 b (by omega))
    have h₁ := available (hy.2 b (by omega))
    have h₂ := h₀.binary h₁ (fun a c => !a && c)
    have h₃ := (h₀.binary h₁ (fun a c => a == c)).binary (ih hx.low hy.low) Bool.and
    exact ((h₂.binary h₃ Bool.or).mono (by omega)).eq fun i => compare_digit (hx.1 i) (hy.1 i)

end Qatlib.Papers.LindbladSim16.MainResults.Boolean
