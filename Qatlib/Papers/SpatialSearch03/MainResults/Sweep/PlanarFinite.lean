/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.PlanarChoice
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.PlanarScale
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Budget
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.JoinSuccess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The finite two-speed planar algorithm with a unit-strength oracle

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

/-- A finite sufficient condition including both clock speeds, the
initial segment, all joining conditions, tracking and readout. -/
theorem planar_finite {B L K g ε σ : ℝ} (hn : 1 < n) (hb : 0 < B)
    (he : 0 < ε) (hs : 0 < σ) (hl : L = 1+8/ε) (hk : K = planarPace L ε σ)
    (hg : 1 ≤ g) (hg' : 2*g ≤ ThetaSums.latSum1 n 2)
    (hm : planarMaximum n L*g ≤ (n:ℝ)) (hr : B/(ε/4*n) ≤ σ) :
    ∃ (T : ℝ) (γ : ℝ → ℝ), T ≤ (ε/4+K*L+3*K)*((n:ℝ)^2/g) ∧
      Adiabatic n 2 B (B+planarMaximum n L) ε σ T γ := by
  have hl1 : 1 ≤ L := by rw [hl];exact le_add_of_nonneg_right (by positivity)
  have hl0 := zero_lt_one.trans_le hl1
  have hg0 := zero_lt_one.trans_le hg
  have hw := width_pos hn (by decide : 0 < 2)
  let Y := Real.sqrt (L*width n 2)
  let Z := Real.sqrt (width n 2/g)
  have hy : 0 < Y := Real.sqrt_pos.mpr (mul_pos hl0 hw)
  have hz : 0 < Z := Real.sqrt_pos.mpr (div_pos hw hg0)
  have hY : Y^2 = L*width n 2 := Real.sq_sqrt (by positivity)
  have hZ : Z^2 = width n 2/g := Real.sq_sqrt (by positivity)
  have hc : g ≤ coupling n 2 Z := by
    apply planar_gain hz _ hg'
    rw [hZ,mul_div_cancel₀ _ hg0.ne']
  have ht := planarPace_control hl1 he hs
  rw [← hk] at ht
  obtain ⟨hk0,hk1,hk2⟩ := ht
  obtain ⟨hM,hu⟩ := planarMaximum_rate hl1 hY
  obtain ⟨hzy,hyl⟩ := planar_coordinates hl1 hg hy hY hZ
  have hv : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hgn := (le_mul_of_one_le_left hg0.le hM).trans hm
  obtain ⟨γ,j⟩ := joined_exists n 2 hb (by positivity : 0 < ε/4*n)
    (by positivity : 0 < K*n/g) (by positivity : 0 < K*(1+Z)) hz hzy rfl
  have h1 := first_sweep_speed n hk0 hm hk1
  have h2 := second_sweep_speed hk0 hz hk1
  have h3 := planar_loss he hl hg0 hk0 hk2 hyl hz
  exact ⟨_,γ,planar_time (by positivity) hk0 hg0 hgn hz hyl hZ,
    j.adiabatic hl0 hw hY.ge hg0 hc hM hu hr h1 h2 h3⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
