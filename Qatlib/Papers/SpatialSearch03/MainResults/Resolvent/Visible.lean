/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Interlacing
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Resolvent weights and vanishing transition coefficients at degenerate poles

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


variable {γ E : ℝ} {w i : V n d}

/-- At a pole the marked coordinate vanishes. Such an eigenstate
cannot contribute to a transition to the marked vertex. -/
theorem dark_level {m : V n d} (he : γ * energy m = level γ w i) :
    state γ w i w = 0 ∧ weight γ w i = 0 := by
  have h := state_mode γ w i m
  rw [he,sub_self,Complex.ofReal_zero,zero_mul] at h
  have hp : conj (mode m w) ≠ 0 := by
    rw [← norm_pos_iff,Complex.norm_conj,mode_norm]
    exact inv_pos.mpr (scale_pos _ _)
  have hw := (mul_eq_zero.mp h.symm).resolve_right hp
  have hx := coefficient γ w i
  rw [hw,zero_mul] at hx
  refine ⟨hw,?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  exact hx.symm

/-- The derivative is positive at every argument away from all poles. -/
theorem derivative_positive (h : ∀ m : V n d, γ * energy m ≠ E) :
    0 < deriv (secular γ n d) E := by
  rw [(slope_derivative h).deriv,slope]
  refine mul_pos (inv_pos.mpr (volume_pos n d)) (sum_pos ?_ univ_nonempty)
  exact fun m _ => sq_pos_of_ne_zero (inv_ne_zero (sub_ne_zero.mpr (h m)))

/-- Equations (28) and (30), expressed as identities for the full spectral basis. -/
theorem visible_overlaps (hp : ∀ m : V n d, γ * energy m ≠ level γ w i) :
    ‖state γ w i w‖^2 = (deriv (secular γ n d) (level γ w i))⁻¹ ∧
    mass γ w i = ((n:ℝ)^d * level γ w i ^ 2 *
      deriv (secular γ n d) (level γ w i))⁻¹ := by
  rw [(slope_derivative hp).deriv]
  have h := mass_slope hp
  refine ⟨?_,(mul_eq_one_iff_inv_eq₀ (left_ne_zero_of_mul_eq_one h)).mp h |>.symm⟩
  rw [state_marked,norm_mul,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Complex.norm_conj,mul_pow,mul_pow,sq_abs,sq_abs,
    Real.sq_sqrt (volume_pos n d).le,← mass]
  symm
  apply (mul_eq_one_iff_inv_eq₀ (show slope γ n d (level γ w i) ≠ 0 from
    (by rw [← (slope_derivative hp).deriv];exact (derivative_positive hp).ne'))).mp
  linarith only [h]

/-- The signed coefficient in the physical transition expansion. -/
theorem visible_weight (hp : ∀ m : V n d, γ * energy m ≠ level γ w i) :
    weight γ w i = -(Real.sqrt ((n:ℝ)^d))⁻¹ *
      (level γ w i * deriv (secular γ n d) (level γ w i))⁻¹ := by
  have hE : level γ w i ≠ 0 := by simpa using (hp 0).symm
  have hF := derivative_positive hp
  have hv := volume_pos n d
  have hh := scale_pos n d
  rw [weight,(visible_overlaps hp).2]
  field_simp
  rw [Real.sq_sqrt hv.le]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
