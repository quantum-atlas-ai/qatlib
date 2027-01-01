/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGibbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Root acceptance outside a thin cap of the bush

For the cost in Section 6 of arXiv:quant-ph/0201031v1, once the unit uphill
rate drops to 63/64, a root proposal from the off branch is exponentially
unlikely outside a cap with at most one missing leaf in eighty. Inside the
cap we use a weight with an explicitly summable mass.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- Exponential allowance per step away from the cap. -/
def allowance (n : ℕ) := 2 * (9999/10000:ℝ)^n

/-- Penalty at a given leaf configuration. -/
def charge (z : Bits n) := (21/20:ℝ)^n * (1/16:ℝ)^(n-hammingWeight z)

/-- The allowance is nonnegative at all sizes. -/
theorem allowance_nonneg (n : ℕ) : 0 ≤ allowance n := by
  unfold allowance
  positivity

/-- The cap penalty is positive on every string. -/
theorem charge_nonneg (z : Bits n) : 0 ≤ charge z := by
  unfold charge
  positivity

/-- The entire cap, including the unique target leaf configuration,
has penalty at least one. -/
theorem charge_covers {z : Bits n} (hz : 80 * (n-hammingWeight z) ≤ n) :
    1 ≤ charge z := by
  have ha : (16:ℝ)^(n-hammingWeight z) ≤ (21/20:ℝ)^n := by
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (16:ℝ) ≤ (21/20:ℝ)^80) _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hz
  rw [charge,one_div,inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
  exact ha

/-- Summing over the unweighted set of leaves only costs a factor
of 357/320 per leaf, by the exact bush partition function. -/
theorem charge_sum (n : ℕ) : ∑ z : Bits n, charge z = (357/320:ℝ)^n := by
  have h := partition n (1/16)
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at h
  simp only [weight,ite_true,Bool.false_eq_true,ite_false,sum_const,card_univ,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at h
  rw [add_comm,add_left_cancel_iff] at h
  simp only [charge,← mul_sum,h,← mul_pow]
  norm_num

/-- Below the cap the root must pay at least one uphill unit for
every eighty leaves, up to the single root penalty in Eq. (35). -/
theorem off_accept {b : Bath} (hb : b.rate ≤ 63/64) (z : Bits n)
    (hz : n < 80 * (n-hammingWeight z)) :
    b.accept (energy (true,z) - energy (false,z)) ≤ allowance n := by
  let m := n-hammingWeight z
  have hm : 1 ≤ m := by unfold m; omega
  have he : energy (true,z) - energy (false,z) = ((m-1:ℕ):ℝ) := by
    simp only [energy,bushCost_true,bushCost_false,Nat.cast_sub hm]
    rw [show (m:ℝ) = n-(hammingWeight z:ℝ) from Nat.cast_sub (weight_le z),Nat.cast_one]
  rw [he,Bath.up,allowance]
  refine (pow_le_pow_left₀ b.rate_bounds.1 hb _).trans ?_
  have h₁ : (63/64:ℝ)^m ≤ (9999/10000:ℝ)^n := by
    refine (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (63/64:ℝ) ≤ (9999/10000:ℝ)^80) m).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hz.le
  have h₂ : (63/64:ℝ)^(m-1) * (63/64) = (63/64:ℝ)^m := by
    rw [← pow_succ,Nat.sub_add_cancel hm]
  linarith [show 0 ≤ (63/64:ℝ)^m by positivity]

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
