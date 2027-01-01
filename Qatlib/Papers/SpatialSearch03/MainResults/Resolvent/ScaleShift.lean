/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LeadingScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A uniform change of scale in the critical amplitude formula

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


variable {γ ε J q : ℝ}

/-- Perturbing both the coefficient and the clock by q costs O(ε) on
bounded time intervals, without division by the sine. -/
theorem shifted_sine {v : ℝ} (hq : 0 < q) (hr : |q-1| ≤ ε) (he : ε ≤ 1/2) (τ : ℝ)
    (hv : |v - (|Real.sin (q*τ)|)| ≤ (408 + 36*|q*τ|) * ε) :
    |q*v - (|Real.sin τ|)| ≤ (817 + 146*|τ|) * ε := by
  have hp := (abs_nonneg _).trans hr
  have hu : q ≤ 2 := by linarith [(abs_le.mp hr).2]
  have hτ := mul_le_mul_of_nonneg_right hu (abs_nonneg τ)
  rw [abs_mul,abs_of_pos hq] at hv
  have h1 : |q*(v - (|Real.sin (q*τ)|))| ≤ 2*((408 + 72*|τ|)*ε) := by
    rw [abs_mul,abs_of_pos hq]
    exact mul_le_mul hu (hv.trans (mul_le_mul_of_nonneg_right (by linarith) hp))
      (abs_nonneg _) (by norm_num)
  have h2 : |q * ((|Real.sin (q*τ)|) - (|Real.sin τ|))| ≤ 2 * (ε*|τ|) := by
    rw [abs_mul,abs_of_pos hq]
    have hs := (abs_abs_sub_abs_le_abs_sub _ _).trans (Real.abs_sin_sub_sin_le (q*τ) τ)
    rw [← sub_one_mul q τ,abs_mul] at hs
    exact mul_le_mul hu (hs.trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _)))
      (abs_nonneg _) (by norm_num)
  have h3 : |(q-1) * (|Real.sin τ|)| ≤ ε := by
    rw [abs_mul,abs_abs]
    exact (mul_le_mul hr (Real.abs_sin_le_one _) (abs_nonneg _) hp).trans_eq (mul_one _)
  obtain ⟨v₁,v₂⟩ := abs_le.mp h1
  obtain ⟨v₃,v₄⟩ := abs_le.mp h2
  obtain ⟨v₅,v₆⟩ := abs_le.mp h3
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The amplitude prediction using a supplied leading term J instead
of the finite second moment. -/
theorem Fine.prediction (a : Fine n d γ ε) (hn : 1 < n) (hd : 0 < d)
    (hj : 0 < J) (he : |J - latSum2 n d| ≤ ε * latSum2 n d)
    (w : V n d) (τ : ℝ) :
    |‖signal γ w (τ * Real.sqrt ((n:ℝ)^d * J) / γ)‖ /
      (γ / Real.sqrt J) - (|Real.sin τ|)| ≤ (817 + 146*|τ|)*ε := by
  have hs := latSum2_pos hn hd
  have hp := Real.sqrt_pos.mpr hs
  have hq := Real.sqrt_pos.mpr hj
  have hg := a.rate
  have h := a.sine w (Real.sqrt J / Real.sqrt (latSum2 n d) * τ)
  rw [clock_shift hn hd,amplitude_eq] at h
  have hu := shifted_sine (div_pos hq hp) (root_ratio hs hj he) a.half τ h
  rw [show ∀ v : ℝ, v / (γ / Real.sqrt J) = (Real.sqrt J / Real.sqrt (latSum2 n d)) *
    (v / (γ / Real.sqrt (latSum2 n d))) by intro v;field_simp]
  exact hu

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
