/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A sharp bound on change from the nonzero initial amplitude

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

/-- The right-hand side of (108) controls displacement, not the amplitude itself. -/
theorem signal_change (t : ℝ) :
    ‖signal γ w t - signal γ w 0‖ ≤ |t| * (Real.sqrt ((n : ℝ)^d))⁻¹ := by
  rw [signal_sum,signal_sum,← sum_sub_distrib,← absolute_moment γ w,mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [phase_start,← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phase_lipschitz _ _) (abs_nonneg _)

theorem signal_initial_norm :
    ‖signal γ w 0‖ = (Real.sqrt ((n : ℝ)^d))⁻¹ := by
  rw [signal_at_zero,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos n d)]

/-- Two-sided estimate, valid at every real time and for arbitrary coupling. -/
theorem signal_window (t : ℝ) :
    |‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d) - 1| ≤ |t| := by
  have h := (abs_norm_sub_norm_le (signal γ w t) (signal γ w 0)).trans (signal_change γ w t)
  rw [signal_initial_norm] at h
  have hs := scale_pos n d
  have h' := mul_le_mul_of_nonneg_right h hs.le
  rw [← abs_of_pos hs,← abs_mul,sub_mul,abs_of_pos hs,inv_mul_cancel₀ hs.ne',
    mul_assoc,inv_mul_cancel₀ hs.ne',mul_one] at h'
  exact h'

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
