/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Arrival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform tracking and success estimates for the complete schedule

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

/-- A Hilbert space error of ε relative to any multiple of the marked
ket bounds the total failure probability by ε². -/
theorem probability_of_ket {ι : Type} [DecidableEq ι] [Fintype ι] (w : ι)
    {v : QState ι} (hv : Normalized v) {z : ℂ} {ε : ℝ}
    (he : ‖toEuclidean_fromVec (v-z • Ket w)‖ ≤ ε) : 1 - ε^2 ≤ ‖v w‖^2 := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  have ht : ∑ i ∈ univ.erase w, ‖(v - z • Ket w) i‖^2 =
      ∑ i ∈ univ.erase w, ‖v i‖^2 := by
    refine sum_congr rfl fun i hi => ?_
    simp [Qatlib.Foundations.PureStateMath.Ket,(mem_erase.mp hi).1]
  rw [norm_toEuclidean_fromVec_sq,← add_sum_erase _ _ (mem_univ w),ht] at hs
  unfold Normalized at hv
  rw [← add_sum_erase _ _ (mem_univ w)] at hv
  linarith [sq_nonneg ‖(v - z • Ket w) w‖]

/-- The instantaneous spectral condition holds on the entire time
interval for a single schedule, including the initial ramp. -/
theorem program_tracks (w : V n d) {B L Y q a t : ℝ}
    (hb : 0 ≤ B) (hl : 0 < L) (hw : 0 < width n d) (hy : 0 ≤ Y)
    (hY : L*width n d ≤ Y^2) (ha : 0 < a) (hq : 0 < q)
    (ht : t ∈ Set.Icc 0 (a+q*Y)) :
    TracksAt w (program n d B Y q a) t (errorBound n d L Y q a) := by
  rcases le_total t a with h|h
  · apply (tracks_ramp w q hb hl hw hy hY ha ⟨ht.1,h⟩).mono
    have hp := pathBound_pos d
    exact le_add_of_nonneg_right (by positivity)
  exact tracks_of_profile w (program_last _ _ _ _ _ h) (dynamical_norm n d Y q a t)
    (sweep_distance w B hl hw hY ha hq ⟨h,ht.2⟩)

/-- The terminal state is close to the marked ket up to a phase common
to all possible locations of the unknown vertex. -/
theorem program_final (w : V n d) (B : ℝ) {L Y q a : ℝ}
    (hl : 0 < L) (hw : 0 < width n d) (hy : 0 ≤ Y)
    (hY : L*width n d ≤ Y^2) (ha : 0 < a) (hq : 0 < q) :
    ‖toEuclidean_fromVec (searchState w (program n d B Y q a) (a+q*Y) -
      dynamical n d Y q a (a+q*Y) • Ket w)‖ ≤ errorBound n d L Y q a := by
  have h := sweep_distance w B hl hw hY ha hq
    (Set.right_mem_Icc.mpr (le_add_of_nonneg_right (mul_nonneg hq.le hy)))
  rw [coordinate_end _ _ hq,ground_zero] at h
  exact h

/-- Guaranteed one-shot success, measured in the original position basis. -/
theorem program_hit (w : V n d) (B : ℝ) {L Y q a ε : ℝ}
    (hl : 0 < L) (hw : 0 < width n d) (hy : 0 ≤ Y)
    (hY : L*width n d ≤ Y^2) (ha : 0 < a) (hq : 0 < q)
    (he : errorBound n d L Y q a ≤ ε) :
    1 - ε^2 ≤ hit w (program n d B Y q a) (a+q*Y) :=
  probability_of_ket w (searchState_normalized w (program_continuous _ _ _ _ _ _) _)
    ((program_final w B hl hw hy hY ha hq).trans he)

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
