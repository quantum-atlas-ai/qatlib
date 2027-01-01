/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.BumpEstimate
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The normalized switching profile

We integrate the density of [ElgartHagedorn2012SwitchAdiab, Section I.A]
from zero since it vanishes on the entire negative half-line. The result
satisfies all conditions in (I.6).
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation

open Set

open scoped ContDiff

/-- Normalization constant β, the reciprocal mass of the bump. -/
def beta : ℝ := (∫ t in (0 : ℝ)..1, bump t)⁻¹

private theorem mass_pos : 0 < ∫ t in (0 : ℝ)..1, bump t := by
  refine intervalIntegral.integral_pos zero_lt_one smooth_bump.continuous.continuousOn
    (fun _ _ => expNegInvGlue.nonneg _) ⟨1 / 2, by constructor <;> norm_num, ?_⟩
  exact expNegInvGlue.pos_of_pos (by norm_num)

/-- The integral defining the normalizing constant is strictly positive. -/
theorem beta_pos : 0 < beta := inv_pos.mpr mass_pos

/-- Cumulative integral of the normalized switching density. -/
def profile (x : ℝ) : ℝ := beta * ∫ t in (0 : ℝ)..x, bump t

/-- The derivative of the profile at every real time equals the normalized bump. -/
theorem profile_derivative (x : ℝ) : HasDerivAt profile (beta * bump x) x :=
  (smooth_bump.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul beta

private theorem derivative_eq : deriv profile = fun t => beta * bump t :=
  funext fun x => (profile_derivative x).deriv

/-- The integrated profile is nondecreasing on the entire real line. -/
theorem monotone_profile : Monotone profile := by
  apply monotone_of_deriv_nonneg (fun x => (profile_derivative x).differentiableAt)
  intro x
  rw [derivative_eq]
  exact mul_nonneg beta_pos.le (expNegInvGlue.nonneg _)

/-- The normalized profile satisfies (I.6) and increases strictly between its endpoints. -/
theorem profile_properties :
    ContDiff ℝ ∞ profile ∧ Function.support (deriv profile) ⊆ Icc (0 : ℝ) 1 ∧
    profile 0 = 0 ∧ profile 1 = 1 ∧ StrictMonoOn profile (Icc 0 1) := by
  have hd : ContDiff ℝ ∞ profile := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun x => (profile_derivative x).differentiableAt, ?_⟩
    rw [derivative_eq]
    exact contDiff_const.mul smooth_bump
  have hp : Function.support (deriv profile) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    by_contra h
    have hn : x * (1 - x) ≤ 0 := by
      by_cases hx' : 0 ≤ x
      · exact mul_nonpos_of_nonneg_of_nonpos hx'
          (sub_nonpos.mpr (le_of_not_ge fun ht => h ⟨hx', ht⟩))
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx') (by linarith)
    apply hx
    rw [derivative_eq]
    simp only [bump, expNegInvGlue.zero_of_nonpos hn, mul_zero]
  refine ⟨hd, hp, by simp [profile], inv_mul_cancel₀ mass_pos.ne', ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hd.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [derivative_eq]
  exact mul_pos beta_pos (expNegInvGlue.pos_of_pos (mul_pos hx.1 (sub_pos.mpr hx.2)))

/-- Every derivative of positive order k of the normalized profile is bounded
by β k^(2k) on the closed interval. -/
theorem profile_bound (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDeriv k profile x‖ ≤ beta * (k : ℝ) ^ (2 * k) := by
  obtain _ | n := k
  · omega
  have hb := beta_pos
  rw [iteratedDeriv_succ', derivative_eq, iteratedDeriv_const_mul _
    (smooth_bump.of_le (by simp)).contDiffAt, norm_mul, Real.norm_eq_abs beta, abs_of_pos hb]
  refine mul_le_mul_of_nonneg_left ((bump_bound n x hx).trans ?_) hb.le
  have he : (1 : ℝ) ≤ ↑(n + 1 : ℕ) := by exact_mod_cast hk
  exact (pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr (Nat.le_succ n)) _).trans
    (pow_le_pow_right₀ he (by omega))

end Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation
