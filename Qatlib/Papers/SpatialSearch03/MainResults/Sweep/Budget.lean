/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.GainRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite speed and runtime estimates for two planar segments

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

/-- A logarithmic gain at most n and a width at most n² keep the
intermediate coordinate in the correct range. -/
theorem planar_coordinates {L g Y Z : ℝ} (hl : 1 ≤ L) (hg : 1 ≤ g)
    (hy : 0 < Y)
    (hY : Y^2 = L*width n 2) (hZ : Z^2 = width n 2/g) :
    Z ≤ Y ∧ Y ≤ L*n := by
  have hw : 0 ≤ width n 2 := Real.sqrt_nonneg _
  have hp := zero_le_one.trans hl
  constructor
  · apply le_of_sq_le_sq _ hy.le
    rw [hY,hZ]
    exact (div_le_self hw hg).trans (le_mul_of_one_le_left hw hl)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hY]
    exact mul_le_mul (le_self_pow₀ hl (by decide : (2:ℕ) ≠ 0)) (planar_width n) hw
      (sq_nonneg _)

/-- All three portions of the elapsed time in units of n²/g.
The first sweep uses q=Kn/g and the second uses Q=K(1+Z). -/
theorem planar_time {δ K L g Y Z : ℝ} (hδ : 0 < δ) (hk : 0 < K) (hg : 0 < g)
    (hn : g ≤ (n:ℝ)) (hz : 0 < Z) (hy : Y ≤ L*n) (hZ : Z^2 = width n 2/g) :
    δ*n + K*n/g*(Y-Z) + K*(1+Z)*Z ≤ (δ+K*L+3*K)*((n:ℝ)^2/g) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hl : (n:ℝ) ≤ (n:ℝ)^2/g := by
    rw [le_div_iff₀ hg,sq]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  have hu : Z^2 ≤ (n:ℝ)^2 / g :=
    hZ.trans_le (div_le_div_of_nonneg_right (planar_width n) hg.le)
  have h1 := mul_le_mul_of_nonneg_left hl hδ.le
  have h2 : K*n/g*(Y-Z) ≤ K*L*((n:ℝ)^2/g) := by
    refine (mul_le_mul_of_nonneg_left ((sub_le_self Y hz.le).trans hy)
      (by positivity : 0 ≤ K*n/g)).trans_eq ?_
    ring
  have h3 : K*(1+Z)*Z ≤ 3*K*((n:ℝ)^2/g) := by
    have hx : (1+Z)*Z ≤ 3*((n:ℝ)^2/g) := by nlinarith [sq_nonneg (Z-1)]
    linarith [mul_le_mul_of_nonneg_left hx hk.le]
  linarith

/-- The large rate never violates the specified speed at the first
sweep if its cap times the gain fits inside the side length. -/
theorem first_sweep_speed (n : ℕ) [NeZero n] {K g M σ : ℝ} (hk : 0 < K)
    (hm : M*g ≤ (n:ℝ)) (hs : 2/K ≤ σ) :
    2*M/(K*n/g) ≤ σ := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  refine le_trans ?_ hs
  field_simp
  linarith

/-- The low-rate part always obeys the same ceiling. -/
theorem second_sweep_speed {K Z σ : ℝ} (hk : 0 < K) (hz : 0 < Z) (hs : 2/K ≤ σ) :
    2*Z/(K*(1+Z)) ≤ σ := by
  refine le_trans ?_ hs
  field_simp
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
