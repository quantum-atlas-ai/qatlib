/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.IdealPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A uniform beat formula and the leading sinusoid at the search time scale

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


variable {γ x y ε : ℝ}

/-- An exact identity, with the absolute sine retained on later periods. -/
theorem pair_norm (a b t L : ℝ) (hL : 0 ≤ L) :
    ‖(phase a t - phase b t) * ((L/2 : ℝ) : ℂ)‖ =
      L * |Real.sin ((b-a)*t/2)| := by
  have hd : phase a t - phase b t = (phase (a-b) t - 1) * phase b t := by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel]
  have he : phase (a-b) t = Complex.exp (Complex.I * (((b-a)*t : ℝ) : ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [hd,norm_mul,norm_mul,phase_norm,mul_one,he,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ L/2),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

/-- Throughout the fine regime the measured amplitude follows the sine
with the true gap, up to a fixed relative-to-envelope error for every t. -/
theorem Fine.beat (a : Fine n d γ ε) (b : Central n d γ x y)
    (w : V n d) (t : ℝ) :
    |‖signal γ w t‖ - amplitudeScale n d γ * (|Real.sin ((γ*y - -(γ*x))*t/2)|)| ≤
      408 * ε * amplitudeScale n d γ := by
  rw [← pair_norm _ _ _ _ a.amplitude_pos.le]
  exact (abs_norm_sub_norm_le _ _).trans (a.two_levels b w t)

/-- At time τ times the nominal walk time the phase error is at most
36ε |τ|. The estimate is uniform in the marked site. -/
theorem Fine.phase_error (a : Fine n d γ ε) (b : Central n d γ x y) (τ : ℝ) :
    |(γ*y - -(γ*x))*(τ * width n d / γ)/2 - τ| ≤ 36*ε*|τ| := by
  have hh := (a.energy_errors b).2.2
  have hg := a.rate
  rw [show (γ*y - -(γ*x))*(τ * width n d / γ)/2 - τ =
    ((γ*y - -(γ*x)) * width n d - 2*γ) * τ / (2*γ) by field_simp,
    abs_div,abs_mul,abs_of_pos (show 0 < 2*γ by positivity),div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg τ)]

/-- Explicit finite-size replacement for (96) and (99) on a bounded
multiple of the search scale. The relative normalization is by the
peak envelope, so this also gives information at the zeros of the sine. -/
theorem Fine.sine (a : Fine n d γ ε) (w : V n d) (τ : ℝ) :
    |‖signal γ w (τ * width n d / γ)‖ / amplitudeScale n d γ - (|Real.sin τ|)| ≤
      (408 + 36*|τ|) * ε := by
  obtain ⟨x,y,b⟩ := a.central
  let t := τ * width n d / γ
  let z := (γ*y - -(γ*x))*t/2
  have h : |‖signal γ w t‖ / amplitudeScale n d γ - (|Real.sin z|)| ≤ 408*ε := by
    rw [div_sub' a.amplitude_pos.ne',abs_div,abs_of_pos a.amplitude_pos,
      div_le_iff₀ a.amplitude_pos]
    exact a.beat b w t
  have hs := (abs_abs_sub_abs_le_abs_sub (Real.sin z) (Real.sin τ)).trans
    ((Real.abs_sin_sub_sin_le z τ).trans (a.phase_error b τ))
  have ht := abs_sub_le (‖signal γ w t‖ / amplitudeScale n d γ) (|Real.sin z|) (|Real.sin τ|)
  exact ht.trans ((add_le_add h hs).trans_eq (by ring))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
