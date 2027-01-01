/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Critical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp growth of Algorithm 3 away from exponent minus one

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior
open Strategy.Unknown
variable {k : ℝ} {m n : ℕ}

theorem normalized_limit (hk : k < -1) (hn : 1 ≤ n) :
    powerLawMass k n * T k n ≤ (1/(-(k+1)*2^k)) * T k n := by
  rw [powerLawMass_eq_sumPow]
  exact mul_le_mul_of_nonneg_right (sumPow_upper_lt hk n) (nonnegative _ hn)

/-- For the middle regime, the cutoff is of order n raised to minus 1/k. -/
theorem middle_lower (hk : k < -1) :
    IsBigO atTop (fun n : ℕ => (n:ℝ)^(-(1/2+1/k))) (T k) := by
  refine IsBigO.of_bound (256 * (1/(-(k+1)*2^k))) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < n := hn
  have he : (n:ℝ)^(-(1/2+1/k)) = (n:ℝ)^(-(1/k)) / Real.sqrt n := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_sub (by positivity)]
    congr 1
    ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (nonnegative _ hn),he]
  have hd := div_le_div_of_nonneg_right (full_head hk hn) (Real.sqrt_nonneg (n:ℝ))
  rw [mul_div_assoc] at hd
  linarith only [hd,head_payment hk hn,normalized_limit hk hn]

theorem logarithmic_lower : IsBigO atTop (fun n : ℕ => Real.log n) (T (-2)) := by
  refine IsBigO.of_bound (256 * (1/(-((-2:ℝ)+1)*2^(-2:ℝ)))) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Real.log_nonneg h),Real.norm_of_nonneg (nonnegative _ hn)]
  linarith only [harmonic_log hn,harmonic_prefix hn,
    normalized_limit (by norm_num : (-2:ℝ) < -1) hn]

theorem constant_lower (k : ℝ) : IsBigO atTop (fun _ : ℕ => (1:ℝ)) (T k) := by
  refine IsBigO.of_bound 128 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [norm_one,Real.norm_of_nonneg (nonnegative _ hn)]
  have h := two_sided hn (law hn k)
  exact h.1.trans h.2.1

/-- Two-sided versions of the noncritical power bounds and the
logarithmic transition at k=−2 for this particular algorithm. -/
theorem sharp (k : ℝ) :
    ((-1 < k ∧ k < 0) → IsTheta atTop (T k) (fun n => Real.sqrt (n:ℝ))) ∧
    ((-2 < k ∧ k < -1) → IsTheta atTop (T k) (fun n => (n:ℝ)^(-(1/2+1/k)))) ∧
    (k = -2 → IsTheta atTop (T k) (fun n => Real.log (n:ℝ))) ∧
    (k < -2 → IsTheta atTop (T k) (fun _ => (1:ℝ))) := by
  obtain ⟨_,h,h',h''⟩ := unknown_regimes k
  refine ⟨fun a => ⟨uniform_growth k,light_lower a.1 a.2⟩,
    fun a => ⟨h a,middle_lower a.2⟩,?_,fun a => ⟨h'' a,constant_lower k⟩⟩
  rintro rfl
  exact ⟨h' rfl,logarithmic_lower⟩

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
