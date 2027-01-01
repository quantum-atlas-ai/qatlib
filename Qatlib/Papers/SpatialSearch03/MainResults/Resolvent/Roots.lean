/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Green
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical eigenstates and secular roots off the Laplacian poles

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

variable {E : ℝ}

/-- Every off-pole solution gives a physical eigenstate with marked amplitude one. -/
theorem green_eigen (hp : ∀ m : V n d, γ * energy m ≠ E) (hf : secular γ n d E = 1) :
    H γ w *ᵥ green γ w E = (E : ℂ) • green γ w E := by
  apply modes_ext
  intro m
  rw [mode_H,green_at_mark,hf,Complex.ofReal_one,one_mul,inner_smul_state,green_mode]
  have h : ((γ * energy m - E : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hp m))
  rw [Complex.ofReal_inv]
  rw [Complex.ofReal_sub] at h ⊢
  field_simp
  ring

theorem root_level (hp : ∀ m : V n d, γ * energy m ≠ E) (hf : secular γ n d E = 1) :
    ∃ i, level γ w i = E := by
  by_contra! h
  have hz : (basis γ w)ᴴ *ᵥ green γ w E = 0 := by
    funext i
    have he := state_energy γ w i (green γ w E)
    rw [green_eigen γ w hp hf,inner_smul_state] at he
    have hr := sub_eq_zero.mpr he
    rw [← sub_mul] at hr
    exact (mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr
      (Complex.ofReal_injective.ne (Ne.symm (h i))))
  have hg := reconstruct γ w (green γ w E)
  rw [hz,mulVec_zero] at hg
  have ha := green_at_mark γ w E
  rw [← hg,Pi.zero_apply,hf,Complex.ofReal_one] at ha
  exact zero_ne_one ha

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
