/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Coordinates
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized spectral weights from the exact perturbed eigenstates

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

/-- Fourier probabilities for each normalized eigenstate, including any pole subspace. -/
def share (i m : V n d) := ‖Inner (mode m) (state γ w i)‖ ^ 2

theorem share_sum (i : V n d) : ∑ m, share γ w i m = 1 :=
  spectral_weights_sum (modes n d) (state γ w i) (modes_unitary n d) (state_normalized γ w i)

theorem share_nonneg (i m : V n d) : 0 ≤ share γ w i m := sq_nonneg _

theorem share_zero (i : V n d) : share γ w i 0 = mass γ w i := by
  rw [share,mode_zero,← inner_conj_state,norm_star,mass]

theorem share_law (i m : V n d) :
    (γ * energy m - level γ w i)^2 * share γ w i m = level γ w i ^ 2 * mass γ w i := by
  have h := congrArg norm (state_mode γ w i m)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj,mode_norm,
    state_marked,norm_mul,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (scale_pos n d),Complex.norm_conj] at h
  have hs := scale_pos n d
  have h' := congrArg (fun t : ℝ => t^2) h
  simp only [mul_pow,inv_pow,sq_abs] at h'
  unfold share mass
  rw [h']
  field_simp

/-- Resolvent weights away from poles, without assuming a simple spectrum. -/
theorem share_formula (i m : V n d) (h : γ * energy m ≠ level γ w i) :
    share γ w i m = (level γ w i / (γ * energy m - level γ w i)) ^ 2 * mass γ w i := by
  rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr h)),mul_comm]
  exact share_law γ w i m

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
