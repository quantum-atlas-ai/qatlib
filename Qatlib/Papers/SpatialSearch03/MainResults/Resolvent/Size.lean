/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite side lengths sufficient for optimal high-dimensional search

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix Claims
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

variable {γ B D g A : ℝ}

theorem high_finite (hn : 1 < n) (hd : 5 ≤ d) (ha : 0 ≤ A)
    (h1 : (A * bound d)^2 ≤ n) (h2 : bound d * (A * bound d + 1)^2 ≤ n)
    (h : Near n d γ 1 A) : Guarantee n d γ 1 (A * bound d) (bound d) := by
  have : NeZero d := ⟨by omega⟩
  have hr : 1 ≤ (n : ℝ) := by exact_mod_cast hn.le
  refine (ambient_high hn hd).guarantee ha ?_ ?_ h
  · rw [mul_one]
    exact h1.trans (le_self_pow₀ hr (by omega))
  · rw [mul_one]
    refine (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (n : ℝ)^4)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hr hd

/-- Sufficient size tests on the whole marginal window. -/
theorem four_finite (hn : 1 < n) (hl : 1 ≤ Real.log n) (ha : 0 ≤ A)
    (h1 : 4 * (A * bound 4)^2 ≤ n)
    (h2 : bound 4 * (A * bound 4 + 1)^2 ≤ Real.log n)
    (h : Near n 4 γ (Real.log ((n : ℝ)^4)) A) :
    Guarantee n 4 γ (Real.log ((n : ℝ)^4)) (A * bound 4) (bound 4) := by
  have hr : 1 ≤ (n : ℝ) := by exact_mod_cast hn.le
  have hp := zero_lt_one.trans_le hr
  refine (ambient_four hn hl).guarantee ha ?_ ?_ h
  · rw [Real.log_pow,Nat.cast_ofNat]
    have h3 : Real.log n ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hp]
    refine le_trans (b := (n : ℝ)^2) ?_ (pow_le_pow_right₀ hr (by decide : 2 ≤ 4))
    rw [sq (n : ℝ)]
    linarith [mul_le_mul h1 h3 (zero_le_one.trans hl) hp.le]
  · rw [Real.log_pow,Nat.cast_ofNat,mul_comm _ ((n : ℝ)^4)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
