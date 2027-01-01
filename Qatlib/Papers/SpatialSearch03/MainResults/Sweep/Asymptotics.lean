/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Adiabatic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Reducing the adiabatic runtime to a lattice moment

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

/-- The ramp duration grows at fixed tolerance, so any fixed initial
offset B can be traversed within the prescribed speed. -/
theorem ramp_speed_eventually {d : ℕ} (hd : 0 < d) (B : ℝ) {ε σ : ℝ}
    (he : 0 < ε) (hs : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, B/(ε/4*Real.sqrt ((n:ℝ)^d)) ≤ σ := by
  have ht : Tendsto (fun n : ℕ => ε/4*Real.sqrt ((n:ℝ)^d)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp ((tendsto_pow_atTop hd.ne').comp
      tendsto_natCast_atTop_atTop)).const_mul_atTop (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (B/σ)),
    ht.eventually (eventually_gt_atTop 0)] with n h1 h2
  rw [div_le_iff₀ h2,mul_comm]
  exact (div_le_iff₀ hs).mp h1

/-- A sufficient finite-size condition in terms of the unnormalized
square-root second moment. -/
theorem run_by_width {B ε σ : ℝ} (hn : 1 < n) (hd : 3 ≤ d)
    (hb : 0 < B) (he : 0 < ε) (hs : 0 < σ) (hr : B/(ε/4*Real.sqrt ((n:ℝ)^d)) ≤ σ) :
    ∃ (T : ℝ) (γ : ℝ → ℝ),
      T ≤ timeCap d (ε/4) (8/ε) (pace d ε σ)*width n d ∧
      Adiabatic n d B (rateCap d B (8/ε)) ε σ T γ := by
  let Y := Real.sqrt (8/ε*width n d)
  have hd' : 0 < d := by omega
  have hw := width_pos hn hd'
  have hy : 0 ≤ Y := Real.sqrt_nonneg _
  have hY : Y^2 = 8/ε*width n d := Real.sq_sqrt (by positivity)
  have hk := pace_pos d he hs
  have hp := scale_pos n d
  exact ⟨_,_,time_control hn hd' (by positivity) hk hY,
    adiabatic_program hn hd hb (by positivity) hy hY (by positivity)
      (by positivity) hr (pace_speed d he hs hy) (calibrated_error n d he hs hy)⟩

/-- Any asymptotic bound on the width gives an adiabatic search at the
same time scale, with all parameters uniform in the mark and volume. -/
theorem runs_of_width (hd : 3 ≤ d) {f : ℕ → ℝ} {D : ℝ} (hp : 0 < D)
    (h : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], width n d ≤ D*f n) : RunsWithin d f := by
  intro B ε σ hb he hs
  have hk := pace_pos d he hs
  have hc : 0 < timeCap d (ε/4) (8/ε) (pace d ε σ) := by
    unfold timeCap
    positivity
  refine ⟨rateCap d B (8/ε),timeCap d (ε/4) (8/ε) (pace d ε σ)*D,
    by unfold rateCap; positivity,mul_pos hc hp,?_⟩
  filter_upwards [h,eventually_gt_atTop 1,
    ramp_speed_eventually (show 0 < d by omega) B he hs] with n hf hn hr
  intro inst
  obtain ⟨T,γ,ht,hg⟩ := run_by_width hn hd hb he hs hr
  refine ⟨T,γ,ht.trans ?_,hg⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hf hc.le

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
