/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.RadialRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An integrable global error envelope for the regularized spectral kernel

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ}


open Real Metric
open scoped ENNReal
variable {p : ℕ}

/-- The inner ball, the quarter-radius annulus and the outside part of
the angular cube are bounded by three explicitly integrable functions. -/
def errorEnvelope (d p : ℕ) (k : ℝ) (x : Space d) :=
  (closedBall 0 k⁻¹).indicator (fun _ : Space d => k^d) x +
  radial d k⁻¹ (1/4) (radialRemainder d p k) ‖x‖ +
  (cell d).indicator (fun _ => (16:ℝ)^p) x

/-- Because the fundamental cell has volume one, constants on it are integrable. -/
theorem finite_cell (d : ℕ) : MeasureTheory.volume (cell d) ≠ ⊤ := by
  intro h
  have he := cell_volume d
  rw [Measure.real,h,ENNReal.toReal_top] at he
  exact zero_ne_one he

/-- The regularized moment pulled back to the cell has an ordinary real integral. -/
theorem moment_integrable [NeZero d] (hd : d = 2*p) (j : ℕ) :
    Integrable ((cell d).indicator (angularMoment j p)) := by
  rw [integrable_indicator_iff (cell_measurable d)]
  have hc : Continuous (angularMoment j p (d:=d)) :=
    ((smooth_continuous d j).comp (angles_continuous d)).pow p
  refine (integrableOn_const (C:=((2:ℝ)^j)^d) (finite_cell d)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ angularMoment j p x from
    pow_nonneg (smooth_nonneg _ _) _)]
  exact inner_cap hd j x

/-- Pointwise comparison on the whole Euclidean space, including the
origin, cell boundary and both radial cutoffs. -/
theorem global_envelope [NeZero d] (hd : d = 2*p) (j : ℕ) (x : Space d) :
    |(cell d).indicator (angularMoment j p) x -
      radial d ((2:ℝ)^j)⁻¹ (1/4) (logKernel p) ‖x‖| ≤
      errorEnvelope d p (2^j) x := by
  let k := (2:ℝ)^j
  have hk : 0 < k := by unfold k; positivity
  have h0 : 0 ≤ (closedBall 0 k⁻¹).indicator (fun _ : Space d => k^d) x :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have h1 : 0 ≤ (cell d).indicator (fun _ => (16:ℝ)^p) x :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have h2 : 0 ≤ angularMoment j p x := pow_nonneg (smooth_nonneg _ _) _
  have hs : ‖x‖ ≤ 1/4 → x ∈ cell d := fun h =>
    ball_in_cell d (by rw [mem_ball,dist_zero_right];linarith)
  change |(cell d).indicator (angularMoment j p) x -
    radial d k⁻¹ (1/4) (logKernel p) ‖x‖| ≤ errorEnvelope d p k x
  unfold errorEnvelope radial
  by_cases h : ‖x‖ ∈ Set.Ioc k⁻¹ (1/4)
  · have hx := hs h.2
    rw [Set.indicator_of_mem h,Set.indicator_of_mem h,Set.indicator_of_mem hx]
    exact (annular_compare hd hx h.1 h.2).trans
      ((le_add_of_nonneg_left h0).trans (le_add_of_nonneg_right h1))
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,sub_zero,add_zero]
  by_cases hx : x ∈ cell d
  · rw [Set.indicator_of_mem hx,abs_of_nonneg h2]
    by_cases hi : ‖x‖ ≤ k⁻¹
    · rw [Set.indicator_of_mem (show x ∈ closedBall 0 k⁻¹ by rwa [mem_closedBall,dist_zero_right])]
      exact (inner_cap hd j x).trans (le_add_of_nonneg_right h1)
    · have he : 1/4 ≤ ‖x‖ := le_of_not_gt fun hu =>
        h ⟨lt_of_not_ge hi,hu.le⟩
      rw [Set.indicator_of_mem hx]
      exact (outer_cap hx he j p).trans (le_add_of_nonneg_left h0)
  · rw [Set.indicator_of_notMem hx,abs_zero]
    exact add_nonneg h0 h1

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
