/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.JoinTracking
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Adiabatic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# End-to-end success for two consecutive sweep speeds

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
variable {B Y Z q Q a b : ℝ} {γ : ℝ → ℝ}
variable (j : Joined n d B Y Z q Q a b γ) {L g ε : ℝ}

include j

/-- All-time tracking for the joined schedule, with the original
Hamiltonian and no intermediate measurements. -/
theorem Joined.tracks (w : V n d) (hl : 0 < L) (hw : 0 < width n d)
    (hY : L*width n d ≤ Y^2) (hg : 0 < g) (hc : g ≤ coupling n d Z)
    (he : wholeLoss n d a L g Y Z q Q ≤ ε)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (b+Q*Z)) : TracksAt w γ t ε := by
  obtain ⟨h1,h2⟩ := j.loss_order L hg
  rcases le_or_gt t a with hx|hx
  · have hy := (j.cutoff.trans_le j.order).le
    have hu : coupling n d Y ≤ γ t := by
      rw [j.early _ ⟨ht.1,hx⟩]
      exact le_add_of_nonneg_right (mul_nonneg (div_pos j.offset j.ramp).le (sub_nonneg.mpr hx))
    obtain ⟨u,hz,hg'⟩ := coupling_surjective n d hy hu
    refine tracks_of_profile w hg'.symm (norm_one (α:=ℂ)) ?_
    rw [one_smul]
    exact (arrival_bound w j.continuous hl hw (hY.trans (pow_le_pow_left₀ hy hz 2))
      (show t ∈ Set.Icc 0 a from ⟨ht.1,hx⟩)).trans (h1.trans (h2.trans he))
  rcases le_or_gt t b with hy|hy
  · have hu : t ∈ Set.Icc a b := ⟨hx.le,hy⟩
    exact tracks_of_profile w (j.middle t hu) (dynamical_norm n d Y q a t)
      ((j.middle_close w hl hw hY hg hc hu).trans (h2.trans he))
  have hu : t ∈ Set.Icc b (b+Q*Z) := ⟨hy.le,ht.2⟩
  refine tracks_of_profile w (j.late t hu) ?_
    ((j.late_close w hl hw hY hg hc hu).trans he)
  rw [norm_mul,dynamical_norm,dynamical_norm,one_mul]

/-- The final position measurement succeeds with failure probability
at most the square of the tolerable Euclidean error. -/
theorem Joined.hit (w : V n d) (hl : 0 < L) (hw : 0 < width n d)
    (hY : L*width n d ≤ Y^2) (hg : 0 < g) (hc : g ≤ coupling n d Z)
    (he : wholeLoss n d a L g Y Z q Q ≤ ε) :
    1-ε^2 ≤ Sweep.hit w γ (b+Q*Z) := by
  have hx := j.late_close w hl hw hY hg hc
    (Set.right_mem_Icc.mpr (le_add_of_nonneg_right (mul_pos j.slow j.cutoff).le))
  rw [coordinate_end _ _ j.slow,ground_zero] at hx
  exact probability_of_ket w (searchState_normalized w j.continuous _) (hx.trans he)

/-- One sufficient criterion covering the full joint tracking,
measurement and speed requirements. -/
theorem Joined.adiabatic {σ M : ℝ} (hl : 0 < L) (hw : 0 < width n d)
    (hY : L*width n d ≤ Y^2) (hg : 0 < g) (hc : g ≤ coupling n d Z)
    (hm : 1 ≤ M) (hu : coupling n d Y ≤ M)
    (h1 : B/a ≤ σ) (h2 : 2*M/q ≤ σ) (h3 : 2*Z/Q ≤ σ)
    (he : wholeLoss n d a L g Y Z q Q ≤ ε) :
    Adiabatic n d B (B+M) ε σ (b+Q*Z) γ := by
  have hd := j.descent hm hu h1 h2 h3
  have hp : 0 ≤ coupling n d Y := mul_nonneg (sq_nonneg _) (depth_pos n d Y).le
  obtain ⟨hi,hf⟩ := j.endpoints
  refine ⟨j.duration,j.continuous,by linarith,hf,?_,hd,
    fun w _ ht => j.tracks w hl hw hY hg hc he ht,fun w => j.hit w hl hw hY hg hc he⟩
  exact fun _ ht => hd.range (by linarith) hf ht

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
