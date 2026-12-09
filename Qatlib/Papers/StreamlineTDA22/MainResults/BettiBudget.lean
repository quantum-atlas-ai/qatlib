/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StreamlineTDA22.MainResults.DepthCompose
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two estimation budgets and the rank pilot

[StreamlineTDA22], Appendix D charges both projector-amplitude
experiments. The reciprocal simplex-density factor in the amplified
preparation cancels against the square root of the simplex count. A
constant-factor upper bound on the rank suffices for the same scaling.
-/

set_option autoImplicit false

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- For a rank upper bound within a factor nine, the two inverse-precision
costs, including the amplified preparation for the second experiment, and
the inverse-tolerance budget of the pilot obey the claimed rank dependence.
Counts here are measured in units of a primitive call before filter depth
and independent confidence repetitions are charged. -/
theorem betti_two_budgets {D s β B Δ : ℝ} (hΔ : 0 < Δ) (hΔβ : Δ ≤ β)
    (hβs : β ≤ s) (hsD : s ≤ D) (hβB : β ≤ B) (hBβ : B ≤ 9 * β) :
    (8 * B / Δ) / Real.sqrt (s / D) +
      (8 * Real.sqrt (s * B) / Δ) * Real.sqrt (D / s) +
      12 / Real.sqrt (β / s) ≤ 108 * Real.sqrt (D * β) / Δ := by
  have hβ : 0 < β := hΔ.trans_le hΔβ
  have hs : 0 < s := hβ.trans_le hβs
  have hD : 0 < D := hs.trans_le hsD
  have hB : 0 < B := hβ.trans_le hβB
  have hβs' : 0 < Real.sqrt (β / s) := Real.sqrt_pos.2 (div_pos hβ hs)
  have hsD₁ : 1 ≤ Real.sqrt (D / s) := by
    apply Real.one_le_sqrt.mpr
    exact (one_le_div hs).mpr hsD
  have hrec : (Real.sqrt (s / D))⁻¹ = Real.sqrt (D / s) := by
    rw [← Real.sqrt_inv, inv_div]
  have hrank : Real.sqrt (β * β) = β := by
    rw [← pow_two, Real.sqrt_sq hβ.le]
  have h1 : β * Real.sqrt (D / s) ≤ Real.sqrt (D * β) := by
    calc
      _ = Real.sqrt (β * β) * Real.sqrt (D / s) := congrArg (· * Real.sqrt (D / s)) hrank.symm
      _ = Real.sqrt (β * β * (D / s)) := (Real.sqrt_mul (mul_nonneg hβ.le hβ.le) _).symm
      _ ≤ _ := by
        apply Real.sqrt_le_sqrt
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hs).mpr
        calc
          _ = (D * β) * β := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hβs (mul_nonneg hD.le hβ.le)
  have hX : (8 * B / Δ) / Real.sqrt (s / D) ≤ 72 * Real.sqrt (D * β) / Δ := by
    rw [div_eq_mul_inv (8 * B / Δ), hrec]
    calc
      _ ≤ (8 * (9 * β) / Δ) * Real.sqrt (D / s) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBβ (by norm_num)) hΔ.le) (Real.sqrt_nonneg _)
      _ = 72 * (β * Real.sqrt (D / s)) / Δ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hΔ.le
  have hBroot : Real.sqrt (D * B) ≤ 3 * Real.sqrt (D * β) := by
    calc
      _ ≤ Real.sqrt (D * (9 * β)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hBβ hD.le)
      _ = _ := by
        have h9 : Real.sqrt (9 : ℝ) = 3 := by
          rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [show D * (9 * β) = 9 * (D * β) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), h9]
  have hY : (8 * Real.sqrt (s * B) / Δ) * Real.sqrt (D / s) ≤
      24 * Real.sqrt (D * β) / Δ := by
    calc
      _ = 8 * (Real.sqrt (s * B) * Real.sqrt (D / s)) / Δ := by ring
      _ = 8 * Real.sqrt (D * B) / Δ := by rw [density_cancel hs hB.le]
      _ ≤ 8 * (3 * Real.sqrt (D * β)) / Δ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBroot (by norm_num)) hΔ.le
      _ = _ := by ring
  have hYroot : Real.sqrt (β / s) * Real.sqrt (D * β) = β * Real.sqrt (D / s) := by
    calc
      _ = Real.sqrt ((β / s) * (D * β)) := (Real.sqrt_mul (div_nonneg hβ.le hs.le) _).symm
      _ = Real.sqrt (β * β * (D / s)) := by congr 1; ring
      _ = Real.sqrt (β * β) * Real.sqrt (D / s) := Real.sqrt_mul (mul_nonneg hβ.le hβ.le) _
      _ = _ := congrArg (· * Real.sqrt (D / s)) hrank
  have hpilot : 12 / Real.sqrt (β / s) ≤ 12 * Real.sqrt (D * β) / Δ := by
    apply (div_le_iff₀ hβs').mpr
    have hp : Δ ≤ Real.sqrt (β / s) * Real.sqrt (D * β) := by
      rw [hYroot]
      exact hΔβ.trans (le_mul_of_one_le_right hβ.le hsD₁)
    calc
      12 ≤ (12 * (Real.sqrt (β / s) * Real.sqrt (D * β))) / Δ :=
        (le_div_iff₀ hΔ).mpr (mul_le_mul_of_nonneg_left hp (by norm_num))
      _ = _ := by ring
  calc
    _ ≤ 72 * Real.sqrt (D * β) / Δ + 24 * Real.sqrt (D * β) / Δ +
        12 * Real.sqrt (D * β) / Δ := add_le_add (add_le_add hX hY) hpilot
    _ = _ := by ring

end Qatlib.Papers.StreamlineTDA22.MainResults
