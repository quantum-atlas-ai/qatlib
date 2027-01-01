/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Stream
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite positive sampling measures and their packed moments
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation

/-- A list of abscissas paired with nonnegative integer weights.
Repeated points are allowed, as is the empty measure. -/
abbrev Samples := List (ℕ × ℕ)

/-- Total weight of a sampling measure. -/
def mass : Samples → ℕ
  | [] => 0
  | (_,w)::r => w + mass r

/-- Check the real-coordinate constraint at every point. -/
def valid (D : ℕ) : Samples → Bool
  | [] => true
  | (x,_)::r => decide (x ≤ 2*D) && valid D r

/-- The rounded, scaled moment before the offset for digit storage. -/
def moment (D j : ℕ) : Samples → ℤ
  | [] => 0
  | (x,w)::r => w * sample D (abscissa D x) j + moment D j r

/-- Pack all the weighted moments in a single integer. -/
def total (B D n : ℕ) : Samples → ℕ
  | [] => 0
  | (x,w)::r => w * packet B D x n + total B D n r

/-- Uniform translation of each moment by twice the scaled total mass. -/
def offset (D : ℕ) (r : Samples) (j : ℕ) : ℤ := moment D j r + 2 * D * (mass r : ℤ)

variable {B D n j : ℕ} {r : Samples}

/-- Linearity of the fixed offset when an atom is added. -/
theorem offset_cons (D x w : ℕ) (r : Samples) (j : ℕ) :
    offset D ((x,w)::r) j = w * shifted D x j + offset D r j := by
  simp only [offset,moment,mass,shifted,Nat.cast_add]
  ring

/-- The integer total has the stated moment expansion before digit extraction. -/
theorem total_eq (hn : (n+1)^2 ≤ D) (hv : valid D r) (B : ℕ) :
    (total B D n r : ℤ) = Packing.encode B (offset D r) n := by
  induction r with
  | nil => simp [total,Packing.value,offset,mass,moment]
  | cons a r ih =>
    rcases a with ⟨x,w⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [total,Nat.cast_add,Nat.cast_mul,packet_eq hn hv.1,ih hv.2]
    simp only [Packing.value,offset_cons,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

/-- All translated digits are nonnegative and admit a uniform no-carry bound. -/
theorem offset_bounds (hn : (n+1)^2 ≤ D) (hv : valid D r) (hj : j < n) :
    0 ≤ offset D r j ∧ offset D r j ≤ (4:ℤ) * D * mass r := by
  have hd : 0 < D := (show 0 < (n+1)^2 by positivity).trans_le hn
  have hw : j^2 ≤ D := (Nat.pow_le_pow_left (by omega : j ≤ n+1) _).trans hn
  induction r with
  | nil => simp [offset,moment,mass]
  | cons a r ih =>
    rcases a with ⟨x,w⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨hl,hu⟩ := digit_bound hd hv.1 j hw
    rw [offset_cons,mass,Nat.cast_add]
    constructor
    · exact add_nonneg (mul_nonneg (by positivity) hl) (ih hv.2).1
    · rw [mul_add,mul_comm (w:ℤ)]
      exact add_le_add (mul_le_mul_of_nonneg_right hu (by positivity)) (ih hv.2).2

/-- Read a signed moment out of a packet whose mass is known. -/
def readMoment (B D W P j : ℕ) : ℤ := Packing.digit B P j - 2 * D * W

/-- The extracted integer is exactly the weighted moment, without
overlap from neighboring digits. -/
theorem decode (hn : (n+1)^2 ≤ D) (hv : valid D r) (hb : 4*D*mass r < B) (hj : j < n) :
    readMoment B D (mass r) (total B D n r) j = moment D j r := by
  have he (i : ℕ) (hi : i < n) : 0 ≤ offset D r i ∧ offset D r i < (B:ℤ) := by
    obtain ⟨hl,hu⟩ := offset_bounds hn hv hi
    exact ⟨hl,hu.trans_lt (by exact_mod_cast hb)⟩
  rw [readMoment,total_eq hn hv,Packing.recover _ he hj,offset,add_sub_cancel_right]

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
