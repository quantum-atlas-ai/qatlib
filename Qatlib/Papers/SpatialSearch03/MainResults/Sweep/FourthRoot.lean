/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.CubicCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Explicit vanishing tolerance on the cubic lattice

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

/-- The fourth root of the lattice side, used to let both the error
and the physical speed tend to zero. -/
def stretch (n : ℕ) : ℝ := Real.sqrt (Real.sqrt n)

/-- Its square is the positive square root of the side length. -/
theorem stretch_sq (n : ℕ) : stretch n ^ 2 = Real.sqrt n :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

/-- Its fourth power is the side length. -/
theorem stretch_pow (n : ℕ) : stretch n ^ 4 = n := by
  rw [show 4 = 2*2 from rfl,pow_mul,stretch_sq,Real.sq_sqrt (by positivity)]

/-- The slowdown can increase without bound. -/
theorem stretch_limit : Tendsto stretch atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- Its reciprocal is an explicit vanishing tolerance. -/
theorem tolerance_limit : Tendsto (fun n => (stretch n)⁻¹) atTop (𝓝 0) :=
  stretch_limit.inv_tendsto_atTop

/-- A sufficiently large side permits both the chosen tolerance and
a size-independent maximum hopping rate. -/
theorem tolerance_size {n : ℕ} (h : 2 ≤ stretch n) : 8/(stretch n)⁻¹ ≤ (n:ℝ) := by
  have hx : 0 ≤ stretch n := by linarith
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 3
  rw [div_inv_eq_mul,← stretch_pow n,show 4 = 3+1 from rfl,pow_succ]
  exact mul_le_mul_of_nonneg_right (by norm_num at hh;exact hh) hx

/-- The ramp still fits the stricter speed limit. -/
theorem tolerance_ramp {n : ℕ} {B : ℝ} (h : 0 < stretch n) (hb : 4*B ≤ (n:ℝ)) :
    B/((stretch n)⁻¹/4*Real.sqrt ((n:ℝ)^3)) ≤ (stretch n)⁻¹ := by
  have hr : Real.sqrt ((n:ℝ)^3) = stretch n ^ 6 := by
    rw [← stretch_pow n,← pow_mul,show 4*3 = 6*2 from rfl,pow_mul,
      Real.sqrt_sq (by positivity)]
  rw [hr,div_le_iff₀ (by positivity)]
  rw [← stretch_pow n] at hb
  calc
    B ≤ stretch n ^ 4 / 4 := by linarith
    _ = _ := by field_simp

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
