/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed weights for the full marked-site amplitude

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

/-- Probability of an energy-basis outcome in the uniform initial state. -/
def mass (i : V n d) := ‖Inner (state γ w i) (Uniform (V n d))‖ ^ 2

theorem mass_nonneg (i : V n d) : 0 ≤ mass γ w i := sq_nonneg _

theorem mass_sum : ∑ i, mass γ w i = 1 :=
  state_parseval γ w _ (normalized_uniform (by rw [volume]; exact pow_pos (NeZero.pos n) _))

theorem state_energy (i : V n d) (ψ : QState (V n d)) :
    Inner (state γ w i) (H γ w *ᵥ ψ) = (level γ w i : ℂ) * Inner (state γ w i) ψ := by
  rw [inner_mulVec_adjoint,(H_hermitian γ w).eq,basis_eigen,inner_smul_left_state]
  simp

theorem state_marked (i : V n d) :
    state γ w i w = (-(Real.sqrt ((n : ℝ)^d) : ℂ)) * (level γ w i : ℂ) *
      conj (Inner (state γ w i) (Uniform (V n d))) := by
  have h := state_energy γ w i (Uniform (V n d))
  rw [H_uniform,inner_smul_state] at h
  apply_fun star at h
  rw [star_mul,inner_conj_state,marked_inner,star_mul] at h
  simp only [star_neg,star_inv₀,Complex.star_def,Complex.conj_ofReal] at h
  rw [mul_comm (state _ _ _ _),mul_comm (conj _)] at h
  rw [mul_assoc,← h]
  have hm : (Real.sqrt ((n : ℝ)^d) : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt ((n : ℝ)^d) ≠ 0 by have := NeZero.pos n; positivity)
  rw [← mul_assoc,neg_mul_neg,mul_inv_cancel₀ hm,one_mul]

theorem coefficient (i : V n d) :
    state γ w i w * Inner (state γ w i) (Uniform (V n d)) =
      ((-Real.sqrt ((n : ℝ)^d) * level γ w i * mass γ w i : ℝ) : ℂ) := by
  rw [state_marked,mul_assoc,mass]
  simp only [Complex.ofReal_mul,Complex.ofReal_neg,← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
