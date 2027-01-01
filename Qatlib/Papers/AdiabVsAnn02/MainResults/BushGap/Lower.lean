/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Growth
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform exponential lower bound down to unit physical root strength

A single base covers all interpolation parameters, including the final
region where the off-branch growth estimates would lose uniformity. This
bound is independent of the multiplier whenever its physical strength
lies between one and n.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Real

/-- A conservative reciprocal base for the lower bound. -/
def base : ℝ := 32000 * 2^7 * (10*exp 1)^2

/-- This base is strictly larger than one. -/
theorem two_le_base : 2 ≤ base := by
  have h : (1:ℝ) ≤ 10*exp 1 := by linarith [one_le_exp_iff.mpr zero_le_one]
  have hb : (1:ℝ) ≤ (10*exp 1)^2 := one_le_pow₀ h
  unfold base
  linarith

private theorem growth_cost (hn : 1 ≤ n) :
    2*((n:ℝ)+1)^3 * ((growth n)^2 * (80*n^2) * 2) ≤ base^n := by
  have h₀ : (n:ℝ)+1 ≤ 2^n := by
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  have h₁ : (n:ℝ) ≤ 2^n := by linarith
  have h₂ : (32000:ℝ) ≤ 32000^n :=
    by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32000) hn
  calc
    _ = 32000*((n:ℝ)+1)^3 * n^4 * ((10*exp 1)^n)^2 := by unfold growth; ring
    _ ≤ (32000:ℝ)^n*(2^n)^3 * (2^n)^4 * ((10*exp 1)^n)^2 := by gcongr
    _ = (32000:ℝ)^n * (2^n)^7 * ((10*exp 1)^n)^2 := by ring
    _ = _ := by
      rw [base,mul_pow (32000*2^7:ℝ) _ n,mul_pow (32000:ℝ) _ n,
        ← pow_mul (2:ℝ),mul_comm n 7,pow_mul,
        ← pow_mul (10*exp 1),mul_comm n 2,pow_mul]

/-- The exponential lower estimate holds uniformly along the complete path. -/
theorem lower_at (hn : 1 ≤ n) (hu : strength n d ∈ Set.Icc (1:ℝ) n)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : base⁻¹ ^ n ≤ bushLamGapAt n d s := by
  have hd : 0 < d := pos_of_mul_pos_left (zero_lt_one.trans_le hu.1) (by positivity)
  have hb : 0 < base := by linarith [two_le_base]
  rw [inv_pow]
  rcases le_or_gt (drive s * n) (1/8) with ht|ht
  · refine le_trans ?_ (terminal_bound hn hd.le hu.2 hs ht)
    rw [inv_eq_one_div]
    have hh : base ≤ base^n := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ base by linarith [two_le_base]) hn
    exact one_div_le_one_div_of_le (by norm_num) (two_le_base.trans hh)
  have hp : 0 < drive s := pos_of_mul_pos_left ((by norm_num : (0:ℝ) < 1/8).trans ht)
    (Nat.cast_nonneg _)
  have hr : s < 1 := by unfold drive at hp; linarith
  apply (inv_le_iff_one_le_mul₀' (pow_pos hb n)).mpr
  refine (interior_product hn hd hu ⟨hs.1,hr⟩ ht.le).trans ?_
  exact (le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (growth_cost hn) (positive n hd hs).le)

/-- Lower bound at the actual minimum of the finite path. -/
theorem lower (hn : 1 ≤ n) (hu : strength n d ∈ Set.Icc (1:ℝ) n) :
    base⁻¹ ^ n ≤ bushLamGap n d := by
  obtain ⟨s,hs,he⟩ := bush_attains n d
  exact (lower_at hn hu hs).trans_eq he

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
