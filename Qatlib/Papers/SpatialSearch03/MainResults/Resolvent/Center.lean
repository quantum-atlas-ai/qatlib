/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ContinuumError
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FiniteCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Detuning around the continuum integral implies finite resonance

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

theorem scaled_error (hd : 3 ≤ d) (hn : d+1 < n) :
    (n : ℝ)^d * |continuum d - latSum1 n d| ≤ (n : ℝ)^2 * (3 * budget d) := by
  have h := mul_le_mul_of_nonneg_left (first_moment_error hd hn) (sq_nonneg (n:ℝ))
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ d)] at h
  rwa [abs_sub_comm]

theorem clock_eq (hg : 1 ≤ g) :
    (n : ℝ)^d * Real.sqrt (g / (n : ℝ)^d) = clock n d g := by
  have hn := volume_pos n d
  have hp := zero_lt_one.trans_le hg
  unfold clock
  conv_lhs => lhs; rw [← Real.sqrt_sq hn.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp

theorem square_le_clock (hg : 1 ≤ g) (hd : 4 ≤ d) :
    (n : ℝ)^2 ≤ clock n d g := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul,show 2*2 = (4:ℕ) by decide]
  exact (pow_le_pow_right₀ hn hd).trans (le_mul_of_one_le_right (volume_pos n d).le hg)

theorem near_continuum (hd : 4 ≤ d) (hn : d+1 < n) (hg : 1 ≤ g)
    (h : |γ - continuum d| ≤ A * Real.sqrt (g / (n : ℝ)^d)) :
    Near n d γ g (A + 3 * budget d) := by
  have hv := (volume_pos n d).le
  have ha := mul_le_mul_of_nonneg_left h hv
  rw [mul_left_comm _ A,clock_eq hg] at ha
  have hb := (scaled_error (by omega : 3 ≤ d) hn).trans (mul_le_mul_of_nonneg_right
    (square_le_clock hg hd) (by linarith [budget_ge d]))
  rw [Near,abs_mul,abs_of_nonneg hv]
  refine (mul_le_mul_of_nonneg_left (abs_sub_le γ (continuum d) (latSum1 n d)) hv).trans ?_
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
