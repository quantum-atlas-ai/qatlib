/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.MomentumBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact norm and short-time Fourier displacement estimates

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
    inner_mulVec_adjoint hamiltonianEvolution_conjTranspose hamiltonianEvolution_eigenvector spectral_weights_sum)

variable (γ : ℝ) (w : V n d)

theorem parseval_real {U : Matrix (V n d) (V n d) ℂ} (hu : U ∈ unitaryGroup (V n d) ℂ)
    (ψ : QState (V n d)) :
    ∑ i, ‖Inner (fun j => U j i) ψ‖^2 = ∑ i, ‖ψ i‖^2 := by
  have h := parseval_pair hu ψ ψ
  rw [inner_self] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_sum,h]
  exact sum_congr rfl fun i _ => by
    rw [Complex.normSq_eq_conj_mul_self.symm,Complex.normSq_eq_norm_sq]

theorem moved_component (t : ℝ) (i : V n d) :
    ‖Inner (state γ w i) (evolved γ w t - Uniform (V n d))‖ ≤
      |t| * ‖Inner (state γ w i) (H γ w *ᵥ Uniform (V n d))‖ := by
  rw [inner_sub_state,state_evolved,← sub_one_mul,norm_mul,state_energy,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phase_lipschitz _ _) (norm_nonneg _)

theorem initial_speed :
    ∑ i, ‖(H γ w *ᵥ Uniform (V n d)) i‖^2 = ((n:ℝ)^d)⁻¹ := by
  rw [H_uniform]
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,norm_neg,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (scale_pos n d),mul_pow,inv_pow,Real.sq_sqrt (volume_pos n d).le,
    ← mul_sum]
  rw [show ∑ i, ‖Ket w i‖^2 = 1 from normalized_ket w,mul_one]

theorem displacement_sq (t : ℝ) :
    ∑ i, ‖(evolved γ w t - Uniform (V n d)) i‖^2 ≤ t^2 / (n:ℝ)^d := by
  have h := sum_le_sum (s := univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (moved_component γ w t i) 2
  simp only [mul_pow,sq_abs,← mul_sum] at h
  unfold state at h
  rw [parseval_real (basis_unitary γ w),parseval_real (basis_unitary γ w),initial_speed] at h
  rwa [div_eq_mul_inv]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
