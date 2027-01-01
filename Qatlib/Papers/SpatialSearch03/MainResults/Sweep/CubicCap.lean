/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Cubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A common rate ceiling even as the tracking tolerance tends to zero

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

/-- A smaller uniform rate cap follows from a bound at time zero,
since the schedule is decreasing. -/
theorem Adiabatic.with_cap {B M ε σ T R : ℝ} {γ : ℝ → ℝ}
    (h : Adiabatic n d B M ε σ T γ) (hr : γ 0 ≤ R) :
    Adiabatic n d B R ε σ T γ := by
  refine ⟨h.time,h.continuous,h.start,h.finish,?_,h.slow,h.tracks,h.success⟩
  intro t ht
  refine ⟨(h.bounded _ ht).1,?_⟩
  rcases ht.1.eq_or_lt with he|he
  · rwa [← he]
  exact (sub_pos.mp (h.slow 0 t le_rfl he ht.2).1).le.trans hr

/-- On the cubic lattice an initial coordinate with square at most the
volume has coupling less than seven. -/
theorem cubic_cap {Y L : ℝ} (hl : 0 < L) (hn : L ≤ (n:ℝ))
    (hY : Y^2 = L*width n 3) : coupling n 3 Y ≤ 7 := by
  have h : Y^2/(n:ℝ)^3 ≤ 1 := by
    rw [div_le_iff₀ (volume_pos n 3),one_mul,hY]
    calc
      _ ≤ L*(n:ℝ)^2 := mul_le_mul_of_nonneg_left (third_width n) hl.le
      _ ≤ (n:ℝ)*n^2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      _ = _ := by ring
  have h1 := ThetaSums.latSum1_le (d:=3) (NeZero.pos n) (by decide)
  norm_num at h1
  linarith [coupling_ceiling n 3 Y]

/-- A concrete run with a fixed ceiling B+7. The threshold on the
lattice size permits an accuracy that improves with n. -/
theorem accurate_three {B ε : ℝ} (hn : 1 < n) (hb : 0 < B) (he : 0 < ε)
    (hl : 8/ε ≤ n) (hr : B/(ε/4*Real.sqrt ((n:ℝ)^3)) ≤ ε) :
    ∃ (T : ℝ) (γ : ℝ → ℝ), T ≤ timeCap 3 (ε/4) (8/ε) (pace 3 ε ε)*(n:ℝ)^2 ∧
      Adiabatic n 3 B (B+7) ε ε T γ := by
  let Y := Real.sqrt (8/ε * width n 3)
  have hw := width_pos hn (by decide : 0 < 3)
  have hy : 0 ≤ Y := Real.sqrt_nonneg _
  have hY : Y^2 = 8/ε*width n 3 := Real.sq_sqrt (by positivity)
  have hk := pace_pos 3 he he
  have hp := scale_pos n 3
  have ha : 0 < ε/4*Real.sqrt ((n:ℝ)^3) := by positivity
  have hg := adiabatic_program hn (by decide) hb (by positivity) hy hY ha
    (by positivity) hr (pace_speed 3 he he hy) (calibrated_error n 3 he he hy)
  refine ⟨_,_,(time_control hn (by decide) (by positivity) hk hY).trans ?_,hg.with_cap ?_⟩
  · exact mul_le_mul_of_nonneg_left (third_width n) (by unfold timeCap; positivity)
  · rw [program_start _ _ _ _ _ ha]
    linarith [cubic_cap (by positivity) hl hY]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
