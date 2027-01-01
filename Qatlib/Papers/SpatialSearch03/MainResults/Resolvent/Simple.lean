/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simplicity and total mass of the negative-energy state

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

theorem basis_orthogonal {i j : V n d} (hij : i ≠ j) :
    Inner (state γ w i) (state γ w j) = 0 := by
  have h : (basis γ w)ᴴ * basis γ w = 1 :=
    mem_unitaryGroup_iff'.mp (basis_unitary γ w)
  change ((basis γ w)ᴴ * basis γ w) i j = 0
  rw [h,Matrix.one_apply_ne hij]

theorem state_site_ne (i : V n d) (h : ∀ m : V n d, γ * energy m ≠ level γ w i) :
    state γ w i w ≠ 0 := by
  intro hz
  have hs := state_green γ w i h
  rw [hz,zero_smul] at hs
  have hn := state_normalized γ w i
  rw [hs,normalized_iff_inner_self] at hn
  simp [Qatlib.Foundations.PureStateMath.Inner] at hn

theorem simple_level {i j : V n d} (hi : ∀ m : V n d, γ * energy m ≠ level γ w i)
    (he : level γ w j = level γ w i) : i = j := by
  by_contra h
  have hj : ∀ m : V n d, γ * energy m ≠ level γ w j := by rwa [he]
  have ho := basis_orthogonal γ w h
  rw [state_green γ w j hj,he,inner_smul_state] at ho
  have hz := (mul_eq_zero.mp ho).resolve_left (state_site_ne γ w j hj)
  have hs := inner_smul_state (state γ w i) (green γ w (level γ w i)) (state γ w i w)
  rw [← state_green γ w i hi,(normalized_iff_inner_self _).mp (state_normalized γ w i),
    hz,mul_zero] at hs
  exact one_ne_zero hs

theorem low_at_level (hg : 0 < γ) {δ : ℝ} (hd : 0 < δ) (hf : secular γ n d (-δ) = 1) :
    ∃ i, lowMass γ w = low γ w i ∧ level γ w i = -δ := by
  have hp : ∀ m : V n d, γ * energy m ≠ -δ := fun m =>
    ((neg_neg_of_pos hd).trans_le (mul_nonneg hg.le (energy_nonneg m))).ne'
  obtain ⟨i,he⟩ := root_level γ w hp hf
  refine ⟨i,?_,he⟩
  rw [lowMass,sum_eq_single_of_mem i (mem_univ i)]
  intro j _ hji
  unfold low
  split
  · next hj =>
      exact (hji (simple_level γ w (i := i) (j := j) (by rwa [he])
        ((negative_level γ w hg hd hf j hj).trans he.symm)).symm).elim
  · rfl

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
