/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Marked probabilities and the absolute spectral moment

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

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_smul_left_state inner_conj_state inner_sub_state
    inner_mulVec_adjoint hamiltonianEvolution_eigenvector spectral_weights_sum)

variable (γ : ℝ) (w : V n d)

theorem scale_pos (n d : ℕ) [NeZero n] : 0 < Real.sqrt ((n : ℝ)^d) :=
  Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) _)

theorem marked_mass_sum :
    ∑ i, ‖state γ w i w‖ ^ 2 = 1 := by
  have h := state_parseval γ w (Ket w) (normalized_ket w)
  simp_rw [← inner_conj_state (Ket w),marked_inner,norm_star] at h
  exact h

theorem level_weight (i : V n d) :
    |level γ w i| * |weight γ w i| =
      (Real.sqrt ((n : ℝ)^d))⁻¹ * ‖state γ w i w‖ ^ 2 := by
  have hs := scale_pos n d
  rw [weight,abs_mul,abs_mul,abs_neg,abs_of_pos hs,abs_of_nonneg (mass_nonneg γ w i),
    state_marked,norm_mul,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs,Complex.norm_conj,mass]
  field_simp

theorem absolute_moment :
    ∑ i, |level γ w i| * |weight γ w i| = (Real.sqrt ((n : ℝ)^d))⁻¹ := by
  simp_rw [level_weight]
  rw [← mul_sum,marked_mass_sum,mul_one]

theorem phase_lipschitz (E t : ℝ) : ‖phase E t - 1‖ ≤ |t| * |E| := by
  rw [phase,show (-Complex.I * (t : ℂ)) * (E : ℂ) =
    Complex.I * ((-(t * E) : ℝ) : ℂ) by push_cast; ring]
  simpa only [Real.norm_eq_abs,abs_neg,abs_mul] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(t * E))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
