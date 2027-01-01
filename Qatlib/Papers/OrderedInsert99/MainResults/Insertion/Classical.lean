/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Insertion.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# Classical transcript bounds and a finite logarithmic comparison
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Insertion

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k j : ℕ}


open Real (logb)

/-- Different addresses must have different exact binary transcripts.
Shorter transcripts may be padded to the common worst-case budget. -/
theorem bit_bound {α : Type*} [Fintype α] (f : α → Fin k → Bool)
    (h : Function.Injective f) (hα : 0 < Fintype.card α) :
    logb 2 (Fintype.card α) ≤ k := by
  have hsize : (Fintype.card α:ℝ) ≤ 2^k := by
    exact_mod_cast (show Fintype.card α ≤ 2^k by
      simpa [Fintype.card_fun] using Fintype.card_le_of_injective f h)
  have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hsize
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hh

theorem permutation_bound (f : Equiv.Perm (Fin n) → Fin k → Bool) (h : Function.Injective f) :
    logb 2 (n.factorial:ℝ) ≤ k := by
  simpa [Fintype.card_perm] using bit_bound f h (Fintype.card_pos)

/-- A finite bound for the distinction between log₂(n!) and n log₂(n).
This uses the nth term of the exponential series. -/
theorem factorial_lower (hn : 0 < n) :
    (n:ℝ) * logb 2 n - 2*n ≤ logb 2 (n.factorial:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h₁ := Real.pow_div_factorial_le_exp (n:ℝ) hn'.le n
  have h₂ : Real.exp n ≤ (4:ℝ)^n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
  have h₃ := (div_le_iff₀ hf).mp (h₁.trans h₂)
  have h₄ := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h₃
  have he : logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [Real.logb_mul (by positivity) hf.ne', Real.logb_pow, Real.logb_pow, he] at h₄
  linarith only [h₄]

theorem large (hn : 4096 ≤ n) : 12 ≤ logb 2 (n:ℝ) := by
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
    (show (2:ℝ)^(12:ℕ) ≤ n by norm_num; exact_mod_cast hn)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  exact h

end Qatlib.Papers.OrderedInsert99.MainResults.Insertion
