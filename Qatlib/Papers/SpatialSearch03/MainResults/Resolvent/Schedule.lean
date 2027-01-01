/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.UniformBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite runtime and probability bounds for the physical periodic search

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

theorem width_sq_volume (n d : ℕ) [NeZero n] :
    width n d ^ 2 = (n : ℝ)^d * latSum2 n d := by
  rw [width]
  apply Real.sq_sqrt
  exact mul_nonneg (volume_pos _ _).le
    (mul_nonneg (inv_nonneg.mpr (volume_pos n d).le) (sum_nonneg (fun _ _ => sq_nonneg _)))

theorem success_scaled (γ : ℝ) (w : V n d) (t : ℝ) :
    (‖signal γ w t‖ * width n d)^2 = (n : ℝ)^d * (success γ w t * latSum2 n d) := by
  rw [mul_pow,width_sq_volume,success,mul_left_comm]

/-- One time, chosen before and independently of the marked vertex, gives the
stated success for all vertices. The matching upper bound applies at any time. -/
theorem Tuned.schedule (a : Tuned n d γ B) :
    ∃ t : ℝ, 0 < t ∧
      Real.pi * width n d ≤ 4 * (B+1) * (γ*t) ∧
      2 * (γ*t) ≤ (5*B+4) * (Real.pi * width n d) ∧
      (∀ w : V n d, (2*γ)^2 ≤ loss B ^ 2 * (success γ w t * latSum2 n d)) ∧
      (∀ (w : V n d) (u : ℝ), success γ w u * latSum2 n d ≤ (4*(B+1)*γ)^2) := by
  obtain ⟨x,y,hx,hy,hf,hg⟩ := a.roots
  obtain ⟨ht,hu⟩ := a.phase_time hx hy
  refine ⟨duration γ x y,duration_pos a.positive hx.pos hy.pos,ht,hu,?_,?_⟩
  · intro w
    have h := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg zero_le_two a.positive.le) (Real.sqrt_nonneg _))
      (a.amplitude_at hx hy hf hg w) 2
    rw [mul_pow,Real.sq_sqrt (volume_pos n d).le,mul_pow (loss B),
      success_scaled,mul_left_comm (loss B ^ 2),mul_comm ((2*γ)^2)] at h
    exact le_of_mul_le_mul_left h (volume_pos n d)
  · intro w u
    have h := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) a.scale.le)
      (a.amplitude_ceiling hy hg w u) 2
    rw [success_scaled,mul_pow,Real.sq_sqrt (volume_pos n d).le,mul_comm _ ((n : ℝ)^d)] at h
    exact le_of_mul_le_mul_left h (volume_pos n d)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
