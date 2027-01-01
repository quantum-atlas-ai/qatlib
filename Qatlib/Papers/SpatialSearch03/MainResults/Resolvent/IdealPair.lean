/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.OuterLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Approximating the central coefficients in the spectral expansion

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


variable {γ x y ε : ℝ} {w i j : V n d}

/-- The two real spectral coefficients have opposite signs and are
within a controlled relative error of a common magnitude. -/
theorem Fine.weight_errors (a : Fine n d γ ε) (b : Central n d γ x y)
    (hi : level γ w i = -(γ*x)) (hj : level γ w j = γ*y) :
    |weight γ w i - amplitudeScale n d γ / 2| ≤ 102 * ε * amplitudeScale n d γ ∧
    |weight γ w j + amplitudeScale n d γ / 2| ≤ 102 * ε * amplitudeScale n d γ := by
  obtain ⟨hx,hy,hf,hg⟩ := b
  have hi' : level γ w i = γ*(-x) := by rw [mul_neg,hi]
  have hm := a.coefficient_error (x := -x)
    (by rw [abs_neg,abs_of_pos hx.pos]; linarith [hx.upper])
    (neg_ne_zero.mpr hx.pos.ne') (by rw [mul_neg];exact hf) hi'
  have hp := a.coefficient_error (x := y)
    (by rw [abs_of_pos hy.pos];linarith [hy.upper]) hy.pos.ne' hg hj
  rw [abs_neg,abs_of_pos hx.pos] at hm
  rw [abs_of_pos hy.pos] at hp
  have hn := a.amplitude_pos
  rw [a.weight_identity hi',a.weight_identity hj]
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hm hn.le)
    rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn]
    congr 1
    ring
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hp hn.le)
    rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn,← abs_neg (_ * amplitudeScale n d γ)]
    congr 1
    ring

/-- Replacing both coefficients by the leading magnitude controls the
entire two-mode sum for every physical time. -/
theorem replace_weights {u v s r L K : ℝ} (hu : |u - L/2| ≤ K) (hv : |v + L/2| ≤ K)
    (t : ℝ) :
    ‖(phase s t * (u:ℂ) + phase r t * (v:ℂ)) -
      (phase s t - phase r t) * ((L/2 : ℝ) : ℂ)‖ ≤ 2*K := by
  rw [show (phase s t * (u:ℂ) + phase r t * (v:ℂ)) -
      (phase s t - phase r t) * ((L/2 : ℝ) : ℂ) =
      phase s t * ((u-L/2 : ℝ) : ℂ) + phase r t * ((v+L/2 : ℝ) : ℂ) by push_cast;ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,phase_norm,phase_norm,one_mul,one_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith

/-- The two-level formula bounds the actual matrix-exponential amplitude
for all t, including times much larger than the search scale. -/
theorem Fine.two_levels (a : Fine n d γ ε) (b : Central n d γ x y)
    (w : V n d) (t : ℝ) :
    ‖signal γ w t - (phase (-(γ*x)) t - phase (γ*y) t) *
      ((amplitudeScale n d γ / 2 : ℝ) : ℂ)‖ ≤ 408 * ε * amplitudeScale n d γ := by
  obtain ⟨i,j,hij,hi,hj,ho⟩ := a.ordered b w
  have htail := tail_bound hij (fun l hli hlj =>
    (mul_pos a.rate b.2.1.pos).le.trans (ho l hli hlj).le) t
  obtain ⟨hu,hv⟩ := a.weight_errors b hi hj
  have hh := replace_weights (s:=level γ w i) (r:=level γ w j) hu hv t
  rw [← hi,← hj]
  have triangle (u v z : ℂ) : ‖u-z‖ ≤ ‖u-v‖ + ‖v-z‖ := by
    simpa only [dist_eq_norm] using dist_triangle u v z
  refine (triangle _ _ _).trans ((add_le_add htail hh).trans ?_)
  linarith [(abs_le.mp hu).2,(abs_le.mp hv).2]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
