/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Coefficient
public import Qatlib.Papers.SpatialSearch03.MainResults.ThetaSums.SecularBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourier coordinates of the perturbed eigenvalue equation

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

omit [NeZero n] in
theorem energy_nonneg (m : V n d) : 0 ≤ energy m := dispersion_nonneg _

theorem energy_pos {m : V n d} (hm : m ≠ 0) : 0 < energy m :=
  dispersion_waveVector_pos (NeZero.pos n) hm

@[simp] theorem energy_zero (n d : ℕ) [NeZero n] : energy (0 : V n d) = 0 :=
  (dispersion_waveVector_eq_zero_iff (NeZero.pos n) _).mpr rfl

theorem mode_norm (m x : V n d) :
    ‖mode m x‖ = (Real.sqrt ((n : ℝ)^d))⁻¹ := by
  rw [mode_apply,norm_mul,wave_unit,mul_one,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem mode_diagonal (m x : V n d) :
    mode m x * conj (mode m x) = (((n : ℝ)^d)⁻¹ : ℝ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,mode_norm,inv_pow,Real.sq_sqrt (by positivity)]

theorem mode_H (m : V n d) (ψ : QState (V n d)) :
    Inner (mode m) (H γ w *ᵥ ψ) =
      ((γ * energy m : ℝ) : ℂ) * Inner (mode m) ψ - ψ w * conj (mode m w) := by
  rw [H_apply,inner_sub_state,inner_smul_state,inner_smul_state,inner_mulVec_adjoint,
    (periodicLap_hermitian n d).eq,periodicLap_mode,inner_smul_left_state,
    ← inner_conj_state (Ket w),marked_inner]
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,mul_assoc]

/-- Valid even at degenerate poles, without dividing by a vanishing denominator. -/
theorem state_mode (i m : V n d) :
    ((γ * energy m - level γ w i : ℝ) : ℂ) * Inner (mode m) (state γ w i) =
      state γ w i w * conj (mode m w) := by
  have h := mode_H γ w m (state γ w i)
  rw [basis_eigen,inner_smul_state] at h
  rw [Complex.ofReal_sub,sub_mul,h,sub_sub_cancel]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
