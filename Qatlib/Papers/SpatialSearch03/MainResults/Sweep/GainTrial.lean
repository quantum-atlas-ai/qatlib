/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Tracking
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Tracking on an interval above a specified coupling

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

/-- Improved Euclidean correction bound at high hopping. -/
theorem correction_gain (w : V n d) {g : ℝ} (hy : 0 ≤ y) (hg : 0 < g)
    (hc : g ≤ coupling n d y) :
    ‖toEuclidean_fromVec (correction w y)‖ ≤ pathBound d/g*(1+y) :=
  synthesis_bound (y:=y) w _
    (mul_nonneg (div_nonneg (pathBound_pos d).le hg.le) (by positivity))
    (fun m => gain_transport m hy hg hc)

/-- Improved residual constant on the same interval. -/
theorem correctionSlope_gain (w : V n d) {g : ℝ} (hy : 0 ≤ y) (hg : 0 < g)
    (hc : g ≤ coupling n d y) :
    ‖toEuclidean_fromVec (correctionSlope w y)‖ ≤ pathBound d/g :=
  synthesis_bound (y:=y) w _ (div_nonneg (pathBound_pos d).le hg.le)
    (fun m => gain_transportSlope m hy hg hc)

/-- Residual of the trial state on the high-coupling interval. -/
theorem residual_gain (w : V n d) {g Y q a t : ℝ} (hg : 0 < g)
    (hy : 0 ≤ coordinate Y q a t) (hc : g ≤ coupling n d (coordinate Y q a t)) :
    ‖toEuclidean_fromVec (Complex.I •
      (H (coupling n d (coordinate Y q a t)) w *ᵥ trial w Y q a t) + trialRate w Y q a t)‖ ≤
      pathBound d/g / q^2 := by
  rw [trial_residual,state_smul,norm_mul,norm_mul,dynamical_norm,Complex.norm_I,
    norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,one_mul,one_mul,
    mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (correctionSlope_gain w hy hg hc) (sq_nonneg _)

/-- Both endpoint corrections benefit from the improved denominator. -/
theorem shift_gain (w : V n d) {Y q a t g : ℝ} (hq : 0 < q) (ht : t ∈ Set.Icc a (a+q*Y))
    (hg : 0 < g) (hc : g ≤ coupling n d (coordinate Y q a t)) :
    ‖toEuclidean_fromVec (dynamical n d Y q a t • ground w (coordinate Y q a t) -
      trial w Y q a t)‖ ≤ pathBound d/g * (1+Y)/q := by
  have hy := coordinate_range hq ht
  rw [trial,shape,← smul_sub,sub_sub_cancel,state_smul,dynamical_norm,one_mul,
    state_smul,norm_mul,Complex.norm_I,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hq,one_mul,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((correction_gain w hy.1 hg hc).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hy.2 _)
      (div_nonneg (pathBound_pos d).le hg.le))) hq.le

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
