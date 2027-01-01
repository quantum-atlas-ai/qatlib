/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Moment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Pairing formula for the limiting moment matrix

Use the prime involution on the complement of B₀. Averaging the two
expressions for the nonsymmetric contribution produces Eq. (A.22).
The diagonal and paired diagonal both equal one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


theorem zz_same (x : Bool) : zz x x = 1 := by simp [zz,sgn]

theorem zz_neg (x y : Bool) : zz (!x) y = - zz x y := by rw [zz,zz,sgn_flip,Complex.ofReal_neg]

theorem zz_both (x y : Bool) : zz (!x) (!y) = zz x y := by simp [zz,sgn]

variable (β γ : Fin p → ℝ) (m : ℕ)

/-- Eq. (A.22) for any observable of the path. -/
theorem paired_expectation (g : Bits p → ℂ) :
    ∑ a, weight β γ m a * g a =
      ∑ a with InB0 a, f β a * g a +
      (1/2:ℂ) * ∑ a with ¬ InB0 a, weight β γ m a * (g a - g (prime a)) := by
  let w (a : Bits p) := weight β γ m a
  let S := Finset.univ.filter (fun a : Bits p => ¬ InB0 a)
  have h : ∑ a ∈ S, w a * g a = ∑ a ∈ S, -(w a * g (prime a)) := by
    symm
    apply Finset.sum_bij (fun a _ => prime a)
    · intro a ha
      simpa only [S,Finset.mem_filter,Finset.mem_univ,← symmetric_iff,prime_level] using ha
    · exact fun _ _ _ _ h => (primeEquiv p).injective h
    · intro a ha
      exact ⟨prime a, by simpa only [S,Finset.mem_filter,Finset.mem_univ,← symmetric_iff,prime_level] using ha,
        prime_twice a⟩
    · intro a ha
      unfold w
      rw [weight_prime β γ m (Finset.mem_filter.mp ha).2,neg_mul]
  rw [← Finset.sum_filter_add_sum_filter_not _ InB0]
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [weight,H_symmetric β γ m (Finset.mem_filter.mp ha).2,mul_one]
  · simp only [mul_sub,Finset.sum_sub_distrib]
    rw [Finset.sum_neg_distrib] at h
    unfold w S at h
    linear_combination (1/2:ℂ) * h

/-- The paper's paired moment expression on any two actual indices. -/
theorem G_paired (j k : Pos p) :
    G β γ m j k =
      ∑ a with InB0 a, f β a * zz (a j) (a k) +
      (1/2:ℂ) * ∑ a with ¬ InB0 a, weight β γ m a *
        (zz (a j) (a k) - zz (prime a j) (prime a k)) := by
  rw [G_moment]
  exact paired_expectation β γ m (fun a => zz (a j) (a k))

theorem G_comm (j k : Pos p) : G β γ m j k = G β γ m k j := by
  rw [G_moment,moment,moment]
  exact Finset.sum_congr rfl fun a _ => by rw [zz,zz,sgn_symm]

theorem G_diagonal (j : Pos p) : G β γ m j j = 1 := by
  rw [G_moment,moment]
  simpa only [zz_same,mul_one] using weight_total β γ m

theorem G_opposite (r : Fin p) : G β γ m (left r) (right r) = 1 := by
  have he (a : Bits p) : zz (prime a (left r)) (prime a (right r)) =
      zz (a (left r)) (a (right r)) := by
    rw [prime_left,prime_right]
    split <;> simp only [zz_both]
  rw [G_paired]
  simp only [he,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
  refine Eq.trans ?_ (symmetric_total β)
  refine Finset.sum_congr rfl fun a ha => ?_
  have h : a (left r) = a (right r) := (Finset.mem_filter.mp ha).2 r
  rw [h,zz_same,mul_one]

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
