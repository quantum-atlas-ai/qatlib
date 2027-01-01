/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Negative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Uniform upper bounds for couplings on either side of resonance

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

/-- Scaled amplitude bound retaining the negative spectral mass. -/
theorem scaled_bound (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n d (-δ) = 1)
    (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d) ≤ 2 * ((n : ℝ)^d * δ * lowMass γ w) := by
  have h := mul_le_mul_of_nonneg_right ((signal_upper γ w hg hd hf t).trans
    (sub_le_self _ (inv_nonneg.mpr (Real.sqrt_nonneg _)))) (Real.sqrt_nonneg ((n : ℝ)^d))
  apply h.trans
  have hs := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)^d)
  exact le_of_eq (by linear_combination 2 * δ * lowMass γ w * hs)

theorem low_second_moment (hg : 0 < γ) (hd : 0 < δ)
    (hf : secular γ n d (-δ) = 1) :
    (n : ℝ)^d * δ^2 * lowMass γ w ≤ 1 := by
  rw [← marked_mass_sum γ w,lowMass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold low
  split
  · next hi =>
      rw [state_marked,norm_mul,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,Complex.norm_conj,negative_level γ w hg hd hf i hi,
        mul_pow,mul_pow,sq_abs,sq_abs,neg_sq,Real.sq_sqrt (by positivity),mass]
  · rw [mul_zero]
    exact sq_nonneg _

theorem inverse_bound (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n d (-δ) = 1)
    (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d) ≤ 2 / δ := by
  refine (scaled_bound γ w hg hd hf t).trans ?_
  rw [le_div_iff₀ hd]
  nlinarith [low_second_moment γ w hg hd hf]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
