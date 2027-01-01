/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identification of the unique negative energy without a simplicity assumption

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

/-- Conversely, every off-pole eigenstate is forced to be its own marked amplitude
times the Green function. -/
theorem state_green (i : V n d) (h : ∀ m : V n d, γ * energy m ≠ level γ w i) :
    state γ w i = state γ w i w • green γ w (level γ w i) := by
  apply modes_ext
  intro m
  rw [inner_smul_state,green_mode,Complex.ofReal_inv,
    mul_left_comm (state γ w i w),← state_mode,inv_mul_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (h m))

theorem level_root (i : V n d) (h : ∀ m : V n d, γ * energy m ≠ level γ w i) :
    secular γ n d (level γ w i) = 1 := by
  have hs := state_green γ w i h
  have hm : state γ w i w ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hs
    have hn := state_normalized γ w i
    rw [hs,normalized_iff_inner_self] at hn
    simp [Qatlib.Foundations.PureStateMath.Inner] at hn
  have ht := congrFun hs w
  rw [Pi.smul_apply,smul_eq_mul,green_at_mark] at ht
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one]
  exact mul_left_cancel₀ hm (ht.symm.trans (mul_one _).symm)

/-- The secular root identifies all negative levels, so no other negative phase can enter. -/
theorem negative_level (hg : 0 < γ) {δ : ℝ} (hd : 0 < δ)
    (hf : secular γ n d (-δ) = 1) (i : V n d) (hi : level γ w i < 0) :
    level γ w i = -δ := by
  have h := level_root γ w i (fun m =>
    ((hi.trans_le (mul_nonneg hg.le (energy_nonneg m))).ne'))
  exact (existsUnique_secular_eq_one (d := d) hg (NeZero.pos n)).unique
    ⟨hi,h⟩ ⟨neg_neg_of_pos hd,hf⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
