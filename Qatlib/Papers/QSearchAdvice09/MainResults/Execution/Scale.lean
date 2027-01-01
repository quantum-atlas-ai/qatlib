/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of the integer cutoff at both scales

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior
open Strategy.Unknown
variable {k : ℝ} {m n : ℕ}

/-- Integral cutoff. For −2 < k < −1 it lies between 1 and n. -/
def cutoff (k : ℝ) (n : ℕ) := ⌊(n:ℝ)^(-(1/k))⌋₊

theorem cutoff_bounds (hk : k < -1) (hn : 1 ≤ n) :
    cutoff k n ≤ n ∧ (n:ℝ)^(-(1/k)) ≤ (cutoff k n:ℝ)+1 ∧
    (cutoff k n:ℝ)+1 ≤ 2*(n:ℝ)^(-(1/k)) := by
  have hc : 0 < -k := by linarith
  have ha : 0 < -(1/k) := by rw [← div_neg];positivity
  have hb : -(1/k) ≤ 1 := by rw [← div_neg,div_le_iff₀ hc];linarith
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.one_le_rpow h ha.le
  have hu : (n:ℝ)^(-(1/k)) ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le h hb).trans (Real.rpow_one _).le
  have hf : (cutoff k n:ℝ) ≤ (n:ℝ)^(-(1/k)) := Nat.floor_le (by positivity)
  refine ⟨?_,(Nat.lt_floor_add_one _).le,by linarith only [hl,hf]⟩
  exact_mod_cast hf.trans hu

theorem head_scale (hk : k < -1) (hk' : -2 < k) (hn : 1 ≤ n) :
    ((cutoff k n:ℝ)+1)^(k/2+1) ≤
      2^(k/2+1) * (n:ℝ)^(-(1/2+1/k)) := by
  have he : -(1/k)*(k/2+1) = -(1/2+1/k) := by
    have h : k ≠ 0 := by linarith
    field_simp
  refine (Real.rpow_le_rpow (by positivity) (cutoff_bounds hk hn).2.2
    (by linarith : 0 ≤ k/2+1)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul (Nat.cast_nonneg n),he]

theorem tail_scale (hk : k < -1) (hn : 1 ≤ n) :
    Real.sqrt n * ((cutoff k n:ℝ)+1)^(k+1) ≤ (n:ℝ)^(-(1/2+1/k)) := by
  have hn' : 0 < n := hn
  have he : 1/2 + -(1/k)*(k+1) = -(1/2+1/k) := by
    have h : k ≠ 0 := by linarith
    field_simp
    ring
  have h := Real.rpow_le_rpow_of_nonpos (by positivity) (cutoff_bounds hk hn).2.1
    (by linarith : k+1 ≤ 0)
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (n:ℝ))).trans ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg n),
    ← Real.rpow_add (by positivity),he]

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
