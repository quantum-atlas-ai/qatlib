/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ShortTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Correct repetition costs with initialization or a minimum duration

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

/-- Charging a single unit for initialization gives a lower bound even as t tends to zero. -/
theorem charged_cost {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt ((n : ℝ)^d) / ‖signal γ w t‖ ≤ (1+t) / success γ w t := by
  have h := (abs_le.mp (signal_window γ w t)).2
  rw [abs_of_nonneg ht] at h
  by_cases hz : ‖signal γ w t‖ = 0
  · simp [success,hz]
  have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  rw [success,div_le_div_iff₀ hpos (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right
    (show ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d) ≤ 1+t by linarith) hpos.le]

/-- If t is at least one, a factor of two suffices for the time-only version. -/
theorem long_cost {t : ℝ} (ht : 1 ≤ t) :
    Real.sqrt ((n : ℝ)^d) / ‖signal γ w t‖ ≤ 2 * (t / success γ w t) := by
  rw [← mul_div_assoc]
  exact (charged_cost γ w (by linarith : 0 ≤ t)).trans
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

/-- A denominator-free lower bound that also covers zero success probability. -/
theorem paid_trials {t C : ℝ} (ht : 0 ≤ t)
    (h : ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d) ≤ C) :
    (n : ℝ)^d * success γ w t ≤ C * (1+t) := by
  have ht' := (abs_le.mp (signal_window γ w t)).2
  rw [abs_of_nonneg ht] at ht'
  have h' := mul_le_mul h
    (by linarith : ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d) ≤ 1 + t)
    (by positivity) ((by positivity : 0 ≤ ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d)).trans h)
  rw [← sq,mul_pow,Real.sq_sqrt (by positivity),mul_comm] at h'
  exact h'

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
