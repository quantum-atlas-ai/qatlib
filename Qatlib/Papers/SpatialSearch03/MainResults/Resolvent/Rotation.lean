/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Ground
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A nonnegative decomposition of the rotated signal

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

variable {δ : ℝ}

/-- The real gain from a single spectral component after demodulating the negative level. -/
def gain (δ t : ℝ) (i : V n d) : ℝ :=
  ((phase (δ + level γ w i) t).re - 1) * weight γ w i

theorem gain_nonneg (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n d (-δ) = 1)
    (t : ℝ) (i : V n d) : 0 ≤ gain γ w δ t i := by
  unfold gain
  rcases lt_or_ge (level γ w i) 0 with hi|hi
  · rw [negative_level γ w hg hd hf i hi,add_neg_cancel,phase_zero]
    simp
  have hx := Complex.re_le_norm (phase (δ + level γ w i) t)
  rw [phase_norm] at hx
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx)
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hi)
      (mass_nonneg _ _ _))

theorem rotated_real (δ t : ℝ) :
    (phase δ t * signal γ w t).re = (Real.sqrt ((n : ℝ)^d))⁻¹ + ∑ i, gain γ w δ t i := by
  rw [signal_sum,mul_sum,Complex.re_sum,← weight_sum γ w,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← phase_add,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,gain]
  ring

theorem gain_lower (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n d (-δ) = 1)
    (t : ℝ) (i : V n d) :
    (Real.sqrt ((n : ℝ)^d))⁻¹ + gain γ w δ t i ≤ ‖signal γ w t‖ := by
  have h := Complex.re_le_norm (phase δ t * signal γ w t)
  rw [rotated_real,norm_mul,phase_norm,one_mul] at h
  exact le_trans (add_le_add_right
    (single_le_sum (fun j _ => gain_nonneg γ w hg hd hf t j) (mem_univ i)) _) h

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
