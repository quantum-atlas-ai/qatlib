/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.BothSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform lower bound for the actual positive-level spectral weight

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ B L T x : ℝ}

theorem Tuned.avoids (a : Tuned n d γ B) (b : InBand n d B x) (m : V n d) :
    γ * energy m ≠ γ * x := by
  apply (mul_right_injective₀ a.positive.ne').ne
  by_cases hm : m = 0
  · rw [hm,energy_zero]
    exact b.pos.ne
  · exact (a.inside (by rw [abs_of_pos b.pos]; exact b.upper)
      m (mem_erase.mpr ⟨hm,mem_univ _⟩)).ne'

theorem Tuned.leakage (a : Tuned n d γ B) (b : InBand n d B x)
    {w i : V n d} (he : level γ w i = γ * x) (m : V n d) (hm : m ∈ rest n d) :
    share γ w i m ≤ (2*x)^2 * mass γ w i * (energy m)⁻¹ ^ 2 := by
  have hx := b.pos
  have hp := rest_pos hm
  have hl := a.half_gap (x := x) (by rw [abs_of_pos hx]; exact b.upper) m hm
  rw [abs_of_pos hx] at hl
  have hsub : 0 < energy m - x := by linarith
  have h : x / (energy m - x) ≤ (2*x) * (energy m)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ hsub hp]
    nlinarith [mul_le_mul_of_nonneg_left hl hx.le]
  rw [share_formula γ w i m (he.symm ▸ a.avoids b m),he,← mul_sub,
    mul_div_mul_left _ _ a.positive.ne',mul_right_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hx.le hsub.le) h 2)
    (mass_nonneg γ w i)

/-- Inverse overlap bound for the first positive resonance. -/
def penalty (B : ℝ) := 1 + 16 * (B+1)^2

theorem penalty_pos (B : ℝ) : 0 < penalty B := by unfold penalty; positivity

theorem Tuned.positive_mass (a : Tuned n d γ B) (b : InBand n d B x)
    {w i : V n d} (he : level γ w i = γ * x) :
    1 ≤ penalty B * mass γ w i := by
  have h := sum_le_sum (s := rest n d) (a.leakage b he)
  rw [← mul_sum,← width_sq] at h
  have hi := share_sum γ w i
  rw [← add_sum_erase _ _ (mem_univ 0),share_zero] at hi
  have h1 := pow_le_pow_left₀ (mul_nonneg b.pos.le a.scale.le) b.upper 2
  unfold penalty
  unfold rest at h
  linarith [mul_le_mul_of_nonneg_right h1 (mass_nonneg γ w i)]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
