/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SineLaw
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FineCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform critical-time asymptotics on fixed rescaled intervals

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


/-- The finite envelope is the continuum coupling divided by the square
root of the second lattice moment at the center. -/
theorem amplitude_eq (γ : ℝ) (n d : ℕ) [NeZero n] :
    amplitudeScale n d γ = γ / Real.sqrt (latSum2 n d) := by
  have hv := volume_pos n d
  rw [amplitudeScale,width,Real.sqrt_mul hv.le,mul_div_mul_left _ _ (scale_pos n d).ne']

/-- Leading sine profile at the continuum center, including the critical
dimension four. The error is uniform over both the marked site and a
bounded interval of rescaled times. The moment is the actual finite sum. -/
theorem centered_sine (d : ℕ) (hd : 4 ≤ d) {T η : ℝ} (ht : 0 ≤ T) (he : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ w : V n d, ∀ τ : ℝ, |τ| ≤ T →
      |‖signal (continuum d) w
        (τ * Real.sqrt ((n:ℝ)^d * latSum2 n d) / continuum d)‖ /
        (continuum d / Real.sqrt (latSum2 n d)) - (|Real.sin τ|)| ≤ η := by
  let ε := min (1/2) (η / (408 + 36*T))
  have hp : 0 < ε := by unfold ε; positivity
  obtain ⟨m,h⟩ := fine_center d hd hp (min_le_left _ _)
  refine ⟨m,?_⟩
  intro n hn inst w τ hτ
  have hu := (h n hn).sine w τ
  rw [amplitude_eq,width] at hu
  refine hu.trans ?_
  have h1 := (le_div_iff₀ (by positivity : 0 < 408 + 36*T)).mp
    (show ε ≤ η / (408 + 36*T) from min_le_right _ _)
  linarith [mul_le_mul_of_nonneg_left hτ hp.le]

/-- A later negative half-wave cannot approximate the norm with a
vanishing relative-to-envelope error if one omits the absolute value. -/
theorem signed_sine_obstruction {γ : ℝ} (hg : 0 < γ) (w : V n d) (t : ℝ) :
    1 ≤ |‖signal γ w t‖ / amplitudeScale n d γ - Real.sin (3 * Real.pi / 2)| := by
  have ha : 0 ≤ amplitudeScale n d γ :=
    div_nonneg (mul_nonneg (scale_pos n d).le hg.le) (Real.sqrt_nonneg _)
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_two,sub_neg_eq_add]
  exact (le_add_of_nonneg_left (div_nonneg (norm_nonneg _) ha)).trans (le_abs_self _)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
