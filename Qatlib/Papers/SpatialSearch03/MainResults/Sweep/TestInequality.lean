/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.DifferenceSpeed
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A uniform-mode inequality for all real spectral multipliers

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath.BornBridge

/-- Reverse triangle inequality in the physical norm. -/
theorem state_reverse {ι : Type} [Fintype ι] (u v : QState ι) :
    |‖toEuclidean_fromVec u‖ - ‖toEuclidean_fromVec v‖| ≤ ‖toEuclidean_fromVec (u-v)‖ :=
  abs_norm_sub_norm_le (toEuclidean_fromVec u) (toEuclidean_fromVec v)

/-- Endpoint correction, bounded by the largest multiplier. -/
theorem test_endpoint (w : V n d) {f : V n d → ℝ} {M : ℝ}
    (hm : 0 ≤ M) (hf : ∀ m, |f m| ≤ M) {v : QState (V n d)} (hv : Normalized v) :
    |Real.sqrt (∑ m, f m^2)*mag v 0 -
      ‖toEuclidean_fromVec (weighted f (difference w v))‖| ≤ M := by
  rw [← copies_norm w f v]
  refine (state_reverse _ _).trans ?_
  rw [weighted_difference,sub_sub_cancel]
  exact weighted_bound w hf hm hv

/-- The drop in uniform amplitude times the Euclidean size of f
is bounded by elapsed time times the kinetic multiplier bound, with
one endpoint correction at each end. -/
theorem test_inequality (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {f : V n d → ℝ} {a t E R M : ℝ} (he : 0 ≤ E) (hf : ∀ m, |f m * energy m| ≤ E)
    (hm : 0 ≤ M) (hu : ∀ m, |f m| ≤ M) (ha : a ≤ t)
    (hr : ∀ u ∈ Set.Icc a t, |γ u| ≤ R) :
    Real.sqrt (∑ m, f m^2) * (mag (searchState w γ a) 0 - mag (searchState w γ t) 0) ≤
      R*E*(t-a)+2*M := by
  have hx := abs_le.mp ((state_reverse _ _).trans (difference_move w h he hf ha hr))
  have hs := abs_le.mp (test_endpoint w hm hu (searchState_normalized w h a))
  have ht := abs_le.mp (test_endpoint w hm hu (searchState_normalized w h t))
  linarith

/-- At a fixed target probability the whole elapsed time satisfies
the multiplier inequality with a threshold independent of the
initial rate. -/
theorem test_monotone [NeZero d] (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {p R t : ℝ} (ht : 0 ≤ t) (hm : AntitoneOn γ (Set.Icc 0 t)) (hend : 0 ≤ γ t)
    (hp : 0 < p) (hn : 4 ≤ p*(n:ℝ)^d) (hh : p ≤ hit w γ t)
    (hr : 4*ThetaSums.latSum1 n d ≤ R) (hR : 0 < R) (hs : 4*(n:ℝ)^2 ≤ p * (R*(n:ℝ)^d))
    {f : V n d → ℝ} {E M : ℝ} (he : 0 ≤ E) (hf : ∀ m, |f m * energy m| ≤ E)
    (hM : 0 ≤ M) (hu : ∀ m, |f m| ≤ M) :
    Real.sqrt (∑ m, f m^2) * (p/16) ≤ R*E*t+2*M := by
  obtain ⟨a,ha,hi,hl⟩ := crossing_loss w h ht hm hend hp hn hh hr hR hs
  refine (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)).trans
    ((test_inequality w h he hf hM hu ha.2 hi).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ ha.1) (mul_nonneg hR.le he))
    (le_refl _)

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
