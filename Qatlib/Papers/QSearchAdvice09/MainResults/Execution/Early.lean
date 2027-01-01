/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform quadratic bound for early amplification trials

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset
namespace Schedule
variable {n j : ℕ} {p : ℝ}

/-- Linear growth of the amplitude before taking the square. -/
theorem sine_bound (t : ℝ) (m : ℕ) :
    |Real.sin ((m:ℝ) * t)| ≤ m * |Real.sin t| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

/-- A draw of fewer than m iterations has success at most 4m²p. -/
theorem early_trial (hp : 0 ≤ p) (hu : p ≤ 1) {i m : ℕ} (hi : i < m) :
    Real.sin ((2*(i:ℝ)+1)*Real.arcsin (Real.sqrt p))^2 ≤ 4 * (m:ℝ)^2 * p := by
  have hs := sine_bound (Real.arcsin (Real.sqrt p)) (2*i+1)
  have he : Real.sin (Real.arcsin (Real.sqrt p)) = Real.sqrt p :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr hu)
  rw [he,abs_of_nonneg (Real.sqrt_nonneg _)] at hs
  push_cast at hs
  have hh : 2*(i:ℝ)+1 ≤ 2*m := by exact_mod_cast (show 2*i+1 ≤ 2*m by omega)
  have hw := hs.trans (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg p))
  have hb := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hp,mul_pow] at hb
  norm_num at hb
  exact hb

theorem early_draw (hp : 0 ≤ p) (hu : p ≤ 1) (j : ℕ) :
    AdviceSchedule.amplifiedHit p (width j) ≤ 4 * (algThreeK^j)^2 * p := by
  have hm : 0 < (width j:ℝ) := Nat.cast_pos.mpr (nonempty _)
  refine le_trans (b := 4 * (width j:ℝ)^2 * p) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm.le (floor_pow_le _ growth j) 2) (by norm_num)) hp)
  rw [AdviceSchedule.amplifiedHit,div_le_iff₀ hm]
  refine (sum_le_sum (s := range (width j)) fun i hi =>
    early_trial hp hu (mem_range.mp hi)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem early_hit (hp : 0 ≤ p) (hu : p ≤ 1) (j : ℕ) :
    hit p j ≤ 5 * (algThreeK^j)^2 * p := by
  have ha := mul_nonneg hp (AdviceSchedule.amplifiedHit_mem p (width j)).1
  have hh := one_le_pow₀ (one_le_pow₀ algThreeK_bounds.1.le (n := j)) (n := 2)
  have hb := le_mul_of_one_le_left hp hh
  unfold hit
  linarith only [ha,hb,early_draw hp hu j]

end Schedule

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
