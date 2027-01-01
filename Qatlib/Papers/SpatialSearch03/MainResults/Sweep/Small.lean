/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Lower
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerLimit
public import Qatlib.Papers.SpatialSearch03.MainResults.ThetaSums.LatSum1Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Time lower bounds on the cycle and the square torus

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

open ThetaSums

/-- The general power-moment limit bounds the first moment on a cycle
by a fixed multiple of its side length. -/
theorem line_first_upper :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], latSum1 n 1 ≤ 2*powerConstant 1 1*n := by
  have hp := powerConstant_pos (by decide : 1 < 2*1) (by decide)
  obtain ⟨N,hN⟩ := singular_moment_law (by decide : 1 < 2*1) (by decide)
    (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro inst
  have hx := (abs_lt.mp (hN n hn)).2
  rw [latticePower_one,show 2*1-1 = 1 from rfl,pow_one] at hx
  have hv : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have he : latSum1 n 1/(powerConstant 1 1*n) < 2 := by linarith
  linarith [(div_lt_iff₀ (mul_pos hp hv)).mp he]

/-- On the one-dimensional cycle the elapsed time must be linear in
the number of sites for any continuous descent with fixed success. -/
theorem requires_one : RequiresTime 1 (fun n => (n:ℝ)) := by
  apply requires_of_threshold (by decide)
  intro p hp
  let D := 8*powerConstant 1 1+4/p
  have hc := powerConstant_pos (by decide : 1 < 2*1) (by decide)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D,hd,?_⟩
  filter_upwards [line_first_upper] with n h1
  intro inst
  have hv : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hu : 4/p ≤ D := le_add_of_nonneg_left (by positivity)
  have hh : 8*powerConstant 1 1 ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨D*n,⟨mul_pos hd hv,?_,?_⟩,?_⟩
  · linarith [@h1 inst,mul_le_mul_of_nonneg_right hh hv.le]
  · rw [pow_one]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hu) (sq_nonneg (n:ℝ))]
  · rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hd.le

/-- In dimension two the threshold grows at most logarithmically even
for schedules starting at arbitrarily high rates. -/
theorem threshold_two (n : ℕ) [NeZero n] {p : ℝ} (hp : 0 < p) :
    Threshold n 2 p ((8+4/p)*(1+Real.log n)) := by
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (NeZero.pos n))
  have hd : 0 < 4/p := by positivity
  have hx : 4/p ≤ (8+4/p)*(1+Real.log n) :=
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hl))
  refine ⟨by positivity,?_,?_⟩
  · have hu := mul_le_mul_of_nonneg_right hd.le (show 0 ≤ 1+Real.log n by positivity)
    linarith [latSum1_le_log (NeZero.pos n)]
  · linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hx) (sq_nonneg (n:ℝ))]

/-- A square torus needs at least order N/ln N elapsed time under a
continuous nonincreasing rate with unit oracle strength. -/
theorem requires_two :
    RequiresTime 2 (fun n => (n:ℝ)^2/(1+Real.log n)) := by
  apply requires_of_threshold (by decide)
  intro p hp
  refine ⟨8+4/p,by positivity,?_⟩
  filter_upwards with n
  intro inst
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (NeZero.pos n))
  refine ⟨_,threshold_two n hp,?_⟩
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity : (1+Real.log n) ≠ 0)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by positivity)

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
