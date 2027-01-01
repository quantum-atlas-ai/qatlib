/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Simple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounds from a set of low-momentum modes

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

/-- A single mode close to zero controls the negative-energy part in every basis column. -/
theorem low_le_share (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n d (-δ) = 1)
    {b : ℝ} (m : V n d) (hb : γ * energy m ≤ b * δ) (i : V n d) :
    low γ w i ≤ (1+b)^2 * share γ w i m := by
  unfold low
  split
  · next hi =>
      have hx := negative_level γ w hg hd hf i hi
      have hu := share_law γ w i m
      rw [hx,neg_sq,sub_neg_eq_add] at hu
      have h1 : γ * energy m + δ ≤ (1+b) * δ := by linarith
      have h0 := add_nonneg (mul_nonneg hg.le (energy_nonneg m)) hd.le
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
      rw [← hu,← mul_assoc,← mul_pow,mul_comm δ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (share_nonneg _ _ _ _)
  · exact mul_nonneg (sq_nonneg _) (share_nonneg _ _ _ _)

/-- A box of k low modes suppresses the total resonant mass by a factor k. -/
theorem box_mass (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n d (-δ) = 1)
    {b : ℝ} (s : Finset (V n d)) (hb : ∀ m ∈ s, γ * energy m ≤ b * δ) :
    (s.card : ℝ) * lowMass γ w ≤ (1+b)^2 := by
  obtain ⟨i,hi,_⟩ := low_at_level γ w hg hd hf
  have h := sum_le_sum (s := s) (fun m hm => low_le_share γ w hg hd hf m (hb m hm) i)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  rw [hi]
  refine h.trans ?_
  have hu := sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun m _ _ => share_nonneg γ w i m)
  rw [share_sum] at hu
  exact mul_le_of_le_one_right (sq_nonneg _) hu

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
