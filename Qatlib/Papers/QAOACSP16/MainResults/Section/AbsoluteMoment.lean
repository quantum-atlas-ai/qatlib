/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.Fourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The L¹ estimate in (6.3), including constant-square polynomials

Two applications of Cauchy-Schwarz to the uniform law convert
the fourth moment to a lower bound with constant 3⁻ᵏ.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Bonami

open PredicateFour.CSPModel

variable {V : Type} [Fintype V] [DecidableEq V]
variable {f : (V → Bool) → ℝ} {k : ℕ}

/-- The product of the first two Cauchy-Schwarz bounds. -/
theorem interpolation (f : (V → Bool) → ℝ) :
    moment f 2 ^ 4 ≤ (uniformExpect (fun x => |f x|))^2 * (moment f 2 * moment f 4) := by
  let a (x : V → Bool) := Real.sqrt |f x|
  have hs (x : V → Bool) : a x ^ 2 = |f x| := Real.sq_sqrt (abs_nonneg _)
  have h := cauchy a (fun x => a x * |f x|)
  have h' := cauchy (fun x => |f x|) (fun x => f x ^ 2)
  have he (x : V → Bool) : a x * (a x * |f x|) = f x ^ 2 := by
    rw [← mul_assoc,← sq,hs,← sq,sq_abs]
  simp only [moment,he,mul_pow,hs,sq_abs] at h
  simp only [moment,sq_abs,← pow_mul] at h'
  unfold moment
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

/-- An L¹ lower bound that uses no strict-tail event. -/
theorem absolute (hf : ∀ T, k < T.card → Walsh.coeff f T = 0) :
    Real.sqrt (moment f 2) / 3^k ≤ uniformExpect (fun x => |f x|) := by
  let a := uniformExpect (fun x => |f x|)
  have ha : 0 ≤ a :=
    div_nonneg (Finset.sum_nonneg fun x _ => abs_nonneg (f x)) (Nat.cast_nonneg _)
  rcases (second_nonneg f).eq_or_lt with hz|hp
  · rw [← hz,Real.sqrt_zero,zero_div]
    exact ha
  have hq := (interpolation f).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (fourth hf) hp.le) (sq_nonneg _))
  rw [div_le_iff₀ (by positivity)]
  change _ ≤ a * 3^k
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt hp.le,mul_pow,pow_right_comm,show (3:ℝ)^2 = 9 by norm_num]
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  change _ ≤ a^2 * _ at hq
  linarith only [hq]

/-- The exact printed constant follows from the stronger inequality.
No nonconstancy requirement on the square is necessary. -/
theorem equation63 (hf : ∀ T, k < T.card → Walsh.coeff f T = 0) :
    1/4 * Real.exp (-4*k) * Real.sqrt (uniformExpect fun x => f x ^ 2) ≤
      uniformExpect (fun x => |f x|) := by
  refine le_trans ?_ (absolute hf)
  have hp : (3:ℝ)^k ≤ Real.exp (4*k) := by
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 4]) _
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div]
  change _ * Real.sqrt (moment f 2) / _ ≤ _
  exact div_le_div₀ (by positivity) (by linarith [Real.sqrt_nonneg (moment f 2)])
    (by positivity) hp

end Qatlib.Papers.QAOACSP16.MainResults.Bonami
