/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.Multiproduct.Corollary7Delta.Corollary7
public import Qatlib.Papers.HamLCUSim12.Multiproduct.EtaMaximum

@[expose] public section

/-!
# Parameters of the three-term example for Lemma 11

For [ChildsWiebe2012], pp. 8 and 12, use the maximum from Eq. (21) and take
`k = χ = 2`, `γ = log 8`, `δ = 1/2`. The terminal node in Definition 1 is
then 512. For `m = 3`, `h = 4`, `t = 1`, the scale in Eq. (64) is 40.

Choosing `ε = 5 · 40⁹ / r⁸` makes the repetition threshold in Eq. (64) equal
to the selected positive integer `r`. The same tolerance is the right side
of Eq. (66). These scalar identities leave the operator error and the
probability of a particular path to be evaluated separately.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Papers.HamLCUSim12.Multiproduct
open Qatlib.Papers.HamLCUSim12.Multiproduct.Corollary7Delta

namespace Qatlib.Papers.HamLCUSim12.PathParameters

/-- Corollary 7 at its actual maximizing value of η and δ = 1/2. -/
theorem gamma_threshold :
    1 + Real.log etaMaximum / 2 +
      1 / (2 * 2 : ℝ) * Real.log ((2 * 2 : ℝ) ^ (5 / 2 : ℝ) / (1 / 2)) ≤ Real.log 8 := by
  have hceil := (rounded_power_two etaMaximum etaMaximum_bounds.1 etaMaximum_bounds.2.1).1
  have hlow := Int.le_ceil (Real.exp (2 * gammaReq etaMaximum 2))
  rw [hceil] at hlow
  have hexp : Real.exp (2 * Real.log 8) = 64 := by
    rw [two_mul, Real.exp_add, Real.exp_log (by norm_num)]
    norm_num
  have h : 2 * gammaReq etaMaximum 2 ≤ 2 * Real.log 8 := by
    apply Real.exp_le_exp.mp
    rw [hexp]
    exact hlow.trans (by norm_num)
  have hγ : gammaReq etaMaximum 2 ≤ Real.log 8 := by linarith
  rw [show (2 * 2 : ℝ) ^ (5 / 2 : ℝ) / (1 / 2) =
    2 * (2 * 2 : ℝ) ^ (5 / 2 : ℝ) by ring]
  simpa only [gammaReq, Nat.cast_ofNat] using hγ

/-- The node parametrization γ = log(N)/3 gives the same γ for N = 512. -/
theorem gamma_eq : Real.log 512 / 3 = Real.log 8 := by
  rw [show (512 : ℝ) = 8 ^ 3 by norm_num, Real.log_pow]
  push_cast
  ring

/-- The terminal repetition count is already integral at this γ. -/
theorem terminal_node : Real.exp (Real.log 8 * (2 + 1)) = 512 := by
  rw [show Real.log 8 * (2 + 1) = ((3 : ℕ) : ℝ) * Real.log 8 by norm_num; ring,
    Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_num

/-- Corollary 7 bounds the scalar ratio and the exponential term at this
node. Interpreting the ratio in a measurement protocol needs its own argument. -/
theorem corollary7 :
    4 * kappa 2 512 / (kappa 2 512 + 1) ^ 2 ≤ 1 / 2 ∧
    (2 : ℝ) ^ 2 * Real.exp (-(2 * Real.log 8) * (2 + 1)) ≤ 1 / 2 := by
  have h := corollary7_delta 2 (by decide) (Real.log 8) etaMaximum (1 / 2)
    (Real.log_pos (by norm_num)) (by linarith [etaMaximum_bounds.1]) (by norm_num)
    (by norm_num) etaMaximum_bounds.2.2 multiproductFactorialLowerBound
    (by push_cast; exact gamma_threshold)
  push_cast at h
  rw [show (3 : ℝ) = 2 + 1 by norm_num, terminal_node] at h
  exact h

/-- The tolerance is positive and obeys the hypothesis ε ≤ m h t / k^(4k). -/
theorem epsilon_bounds (r : ℕ) (hr : 160 ≤ r) :
    0 < (5 * 40 ^ 9 : ℝ) / (r : ℝ) ^ 8 ∧
    (5 * 40 ^ 9 : ℝ) / (r : ℝ) ^ 8 ≤ 3 * 4 * 1 / 2 ^ (4 * 2) := by
  have hr' : 160 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpos : 0 < (r : ℝ) := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (pow_pos hpos _)]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 160) hr' 8
  norm_num at hpow ⊢
  linarith

/-- The step 1/r satisfies the inequality in the proof of Lemma 11 and
the small-step requirements of Lemmas 8 and 10. -/
theorem step_bounds (r : ℕ) (hr : 160 ≤ r) :
    (4 / 3 : ℝ) * 3 * 2 * (5 / 3) ^ (2 - 1) * 4 * 1 / (r : ℝ) ≤ Real.log 2 ∧
    4 * (1 / (r : ℝ)) ≤ 3 * Real.log 2 / (4 * 3 * 2 * (5 / 3) ^ (2 - 1)) ∧
    2 * 3 * 2 * (5 / 3) ^ (2 - 1) * 4 * (1 / (r : ℝ)) ≤ 1 / 2 := by
  have hr' : 160 ≤ (r : ℝ) := by exact_mod_cast hr
  have hs := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 160) hr'
  rw [one_div (r : ℝ)] at hs
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_mul_one_div]
    norm_num
    linarith
  · norm_num
    linarith
  · norm_num
    linarith

/-- The real-power threshold in Eq. (64) is attained at equality. -/
theorem eq64 (r : ℕ) (hr : 0 < r) :
    (2 * 3 * (5 / 3) ^ (2 - 1) * 4 * 1 : ℝ) ^ (1 + 1 / (4 * 2) : ℝ) /
      ((5 * 40 ^ 9 / (r : ℝ) ^ 8) / 5) ^ (1 / (4 * 2) : ℝ) = (r : ℝ) := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have hA : (2 * 3 * (5 / 3) ^ (2 - 1) * 4 * 1 : ℝ) = 40 := by norm_num
  have hB : (5 * 40 ^ 9 / (r : ℝ) ^ 8) / 5 = 40 ^ 9 / (r : ℝ) ^ 8 := by ring
  have hn : ((40 : ℝ) ^ 9) ^ (1 / (4 * 2) : ℝ) = 40 ^ (1 + 1 / (4 * 2) : ℝ) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 40)]
    norm_num
  have hd : ((r : ℝ) ^ 8) ^ (1 / (4 * 2) : ℝ) = (r : ℝ) := by
    rw [← Real.rpow_natCast_mul hp.le]
    norm_num
  rw [hA, hB, Real.div_rpow (by positivity) (by positivity), hn, hd,
    div_div_cancel₀ (by positivity)]

/-- The right side of Eq. (66) is exactly the tolerance for the same r. -/
theorem eq66_rhs (r : ℕ) (hr : 0 < r) :
    5 * (r : ℝ) * (2 * 3 * (5 / 3) ^ (2 - 1) * 4 * 1 / (r : ℝ)) ^ (4 * 2 + 1) =
      5 * 40 ^ 9 / (r : ℝ) ^ 8 := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [show (2 * 3 * (5 / 3) ^ (2 - 1) * 4 * 1 : ℝ) = 40 by norm_num, div_pow]
  field_simp

/-- For every integer at or above the example's cutoff, the tolerance and
step assumptions hold and both scalar expressions use this same tolerance. -/
theorem lemma11_parameters (r : ℕ) (hr : 10 ^ 24 ≤ r) :
    let ε := (5 * 40 ^ 9 : ℝ) / (r : ℝ) ^ 8
    0 < ε ∧ ε ≤ 3 * 4 * 1 / 2 ^ (4 * 2) ∧
    (4 / 3 : ℝ) * 3 * 2 * (5 / 3) ^ (2 - 1) * 4 * 1 / (r : ℝ) ≤ Real.log 2 ∧
    (2 * 3 * (5 / 3) ^ (2 - 1) * 4 * 1 : ℝ) ^ (1 + 1 / (4 * 2) : ℝ) /
      (ε / 5) ^ (1 / (4 * 2) : ℝ) = (r : ℝ) ∧
    5 * (r : ℝ) * (2 * 3 * (5 / 3) ^ (2 - 1) * 4 * 1 / (r : ℝ)) ^ (4 * 2 + 1) = ε := by
  have hs : 160 ≤ r := le_trans (by norm_num : 160 ≤ (10 : ℕ) ^ 24) hr
  have hp : 0 < r := lt_of_lt_of_le (by decide : 0 < 160) hs
  obtain ⟨he, hb⟩ := epsilon_bounds r hs
  exact ⟨he, hb, (step_bounds r hs).1, eq64 r hp, eq66_rhs r hp⟩

end Qatlib.Papers.HamLCUSim12.PathParameters
