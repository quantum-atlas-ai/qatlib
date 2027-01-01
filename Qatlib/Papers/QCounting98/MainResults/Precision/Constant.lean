/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.RoughFailure.Precision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A sufficient range for the printed constant twenty and a guarded precision for small counts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Precision

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.RoughFailure
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open scoped Classical

variable {N P t : ℕ} {v : ℝ}

/-- The rough window on p. 11 does force at least half the true count
when the latter is sufficiently large. -/
theorem large (ht : 256 ≤ t)
    (hv : |(t:ℝ)-v| < 2*pi*sqrt t + pi^2) : (t:ℝ)/2 < v := by
  have hh : (256:ℝ) ≤ t := by exact_mod_cast ht
  have hs : 16 ≤ sqrt t := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have h₁ := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (t:ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h₁
  have h₂ := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (Real.sqrt_nonneg (t:ℝ))
  have h₃ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
  linarith only [h₁,h₂,h₃,hh,(abs_lt.mp hv).2]

/-- A lower pilot estimate of half the true count is already sufficient
for the constant twenty in the last call. -/
theorem twenty (hn : 0 < N) (ht : 0 < t) (hv : (t:ℝ)/2 ≤ v) :
    pi*(2+sqrt 6)*sqrt ((t:ℝ)*N) < suggested N v := by
  have hs : sqrt 6 ≤ 245/100 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hh : pi*(2+sqrt 6) < 14 := by
    have he := mul_le_mul Real.pi_lt_d4.le (add_le_add le_rfl hs)
      (show 0 ≤ 2+sqrt 6 by positivity) (by norm_num)
    linarith
  have hp : 0 < (t:ℝ)*N := by positivity
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hh (Real.sqrt_pos.mpr hp))
  unfold suggested
  have h₀ : 0 ≤ v := by linarith [Nat.cast_nonneg (α := ℝ) t]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) N), hp]

/-- One safe choice preserving the multiplier twenty. This only certifies
the observation-dependent precision. The independent full expected-cost
algorithm is `Exact.corollary4`. -/
theorem guarded (hn : 0 < N) (ht : 0 < t)
    (hv : |(t:ℝ)-v| < 2*pi*sqrt t + pi^2) :
    let P := ⌈suggested N (max 256 v)⌉₊
    4 ≤ P ∧ pi*(2+sqrt 6)*sqrt ((t:ℝ)*N) < (P:ℝ) := by
  intro P
  have hs : (t:ℝ)/2 ≤ max 256 v := by
    rcases le_or_gt 256 t with hh | hh
    · exact (large hh hv).le.trans (le_max_right _ _)
    have he : (t:ℝ) < 256 := by exact_mod_cast hh
    exact le_trans (by linarith : (t:ℝ)/2 ≤ 256) (le_max_left _ _)
  have hi : pi*(2+sqrt 6)*sqrt ((t:ℝ)*N) < (P:ℝ) :=
    (twenty hn ht hs).trans_le (Nat.le_ceil _)
  have h₀ : 1 ≤ sqrt ((t:ℝ)*N) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.mul_pos ht hn))
  have h₁ : 6 < pi*(2+sqrt 6) := by nlinarith [Real.pi_gt_three, Real.sqrt_nonneg 6]
  refine ⟨?_,hi⟩
  have he := mul_lt_mul_of_pos_right h₁ (by linarith : 0 < sqrt ((t:ℝ)*N))
  exact_mod_cast (show (4:ℝ) ≤ P by linarith)

end Qatlib.Papers.QCounting98.MainResults.Precision
