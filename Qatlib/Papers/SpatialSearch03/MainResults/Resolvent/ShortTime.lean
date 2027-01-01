/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive-time counterexamples to unrestricted repetition costs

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

/-- The issue persists for positive durations, irrespective of dimension or coupling. -/
theorem short_time {t : ℝ} (ht : 0 < t) (hs : t < 1/2) :
    0 < success γ w t ∧
    t / success γ w t < Real.sqrt ((n : ℝ)^d) / ‖signal γ w t‖ ∧
    t / success γ w t < 4 * (n : ℝ)^d * t := by
  have hx := (abs_le.mp (signal_window γ w t)).1
  rw [abs_of_pos ht] at hx
  have ha : 1/2 < ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d) := by linarith
  have hb := scale_pos n d
  have hp : 0 < ‖signal γ w t‖ :=
    pos_of_mul_pos_left (by linarith : 0 < ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^d)) hb.le
  have hc : 1 < 4 * (n : ℝ)^d * ‖signal γ w t‖ ^ 2 := by
    have h := pow_lt_pow_left₀ ha (by norm_num) (by decide : (2 : ℕ) ≠ 0)
    rw [mul_pow,Real.sq_sqrt (by positivity)] at h
    nlinarith
  unfold success
  refine ⟨by positivity,?_,?_⟩
  · rw [div_lt_div_iff₀ (by positivity) hp]
    nlinarith [mul_lt_mul_of_pos_right (hs.trans ha) hp]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hc ht]

/-- Thus no strictly positive lower bound on t/P can hold for every positive t,
including (110) and (115) whenever their displayed right-hand sides are positive. -/
theorem no_uniform_duration_bound {b : ℝ} (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ 0 < success γ w t ∧ t / success γ w t < b := by
  have h := NeZero.pos n
  let t := min (1/4 : ℝ) (b / (8 * (n : ℝ)^d))
  have ht : 0 < t := by unfold t; positivity
  have hs : t < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  have hr := (le_div_iff₀ (by positivity : 0 < 8 * (n : ℝ)^d)).mp
    (show t ≤ b / (8 * (n : ℝ)^d) from min_le_right _ _)
  obtain ⟨hp,_,hc⟩ := short_time γ w ht hs
  exact ⟨t,ht,hp,hc.trans (by linarith)⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
