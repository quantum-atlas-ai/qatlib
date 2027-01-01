/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Conservation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The kinetic energy exactly equals the gain in success probability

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

/-- Absolute value of one momentum amplitude in the evolved state. -/
def coeff (t : ℝ) (m : V n d) := ‖Inner (mode m) (evolved γ w t)‖

theorem coeff_nonneg (t : ℝ) (m : V n d) : 0 ≤ coeff γ w t m := norm_nonneg _

theorem coeff_sum (t : ℝ) : ∑ m, coeff γ w t m ^ 2 = 1 :=
  spectral_weights_sum (modes n d) _ (modes_unitary n d) (evolved_normalized γ w t)

theorem coeff_le_one (t : ℝ) (m : V n d) : coeff γ w t m ≤ 1 := by
  have h : coeff γ w t m ^ 2 ≤ 1 := by
    rw [← coeff_sum γ w t]
    exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ m)
  nlinarith

theorem kinetic_budget (t : ℝ) :
    γ * (∑ m, energy m * coeff γ w t m ^ 2) =
      success γ w t - ‖Uniform (V n d) w‖^2 := by
  have h := energy_conserved γ w t
  rw [total_energy,total_energy,periodicLap_uniform,kinetic_form,mark_evolved,
    ← Complex.ofReal_sum,← Complex.ofReal_mul] at h
  have hu : Inner (Uniform (V n d)) 0 = 0 := by
    simp [Qatlib.Foundations.PureStateMath.Inner]
  rw [hu,mul_zero,← Complex.ofReal_sub,← Complex.ofReal_zero,
    ← Complex.ofReal_sub,Complex.ofReal_inj] at h
  unfold coeff success
  linarith

theorem signal_fourier (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt ((n:ℝ)^d) ≤ ∑ m, coeff γ w t m := by
  have h := parseval_pair (modes_unitary n d) (Ket w) (evolved γ w t)
  rw [marked_inner,mark_evolved] at h
  rw [h]
  have hs := scale_pos n d
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hs.le).trans ?_
  rw [sum_mul]
  apply le_of_eq
  refine sum_congr rfl fun m _ => ?_
  change ‖conj (Inner (mode m) (Ket w)) * Inner (mode m) (evolved γ w t)‖ * _ = _
  rw [norm_mul,Complex.norm_conj,← inner_conj_state (Ket w),norm_star,marked_inner,
    mode_norm,mul_comm _ ‖_‖,mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]
  rfl

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
