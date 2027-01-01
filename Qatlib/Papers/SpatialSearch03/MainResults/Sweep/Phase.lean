/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.KernelDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Affine path coordinate and dynamical phase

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

open MeasureTheory

/-- During the sweep the coordinate starts at Y at time a and falls to
zero after elapsed time qY. -/
def coordinate (Y q a t : ℝ) := Y - (t-a)/q

/-- Exact initial coordinate. -/
theorem coordinate_start (Y q a : ℝ) : coordinate Y q a a = Y := by
  simp [coordinate]

/-- Exact final coordinate. -/
theorem coordinate_end (Y a : ℝ) {q : ℝ} (hq : 0 < q) :
    coordinate Y q a (a+q*Y) = 0 := by
  simp [coordinate,hq.ne']

/-- The coordinate remains inside the prescribed sweep range. -/
theorem coordinate_range {Y q a t : ℝ} (hq : 0 < q) (ht : t ∈ Set.Icc a (a+q*Y)) :
    coordinate Y q a t ∈ Set.Icc 0 Y := by
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hq).mpr ?_),
    sub_le_self _ (div_nonneg (sub_nonneg.mpr ht.1) hq.le)⟩
  linarith [ht.2]

/-- Coordinate speed for the whole real-line extension. -/
theorem coordinate_deriv (Y q a t : ℝ) :
    HasDerivAt (coordinate Y q a) (-(q⁻¹)) t := by
  rw [← one_div]
  exact (((hasDerivAt_id' t).sub_const a).div_const q).const_sub Y

/-- Continuity of the affine parameter. -/
theorem coordinate_continuous (Y q a : ℝ) : Continuous (coordinate Y q a) :=
  continuous_iff_continuousAt.mpr fun t => (coordinate_deriv Y q a t).continuousAt

/-- The phase accumulates minus the instantaneous ground energy from the
start of the sweep. -/
def dynamical (n d : ℕ) [NeZero n] (Y q a t : ℝ) : ℂ :=
  Complex.exp (((∫ u in a..t, depth n d (coordinate Y q a u) : ℝ) : ℂ)*Complex.I)

/-- No phase at the initial point. -/
theorem dynamical_start (n d : ℕ) [NeZero n] (Y q a : ℝ) :
    dynamical n d Y q a a = 1 := by simp [dynamical]

/-- The continuous dynamical phase has modulus one. -/
theorem dynamical_norm (n d : ℕ) [NeZero n] (Y q a t : ℝ) :
    ‖dynamical n d Y q a t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Its derivative cancels the instantaneous ground energy in the
time-dependent equation. -/
theorem dynamical_deriv (n d : ℕ) [NeZero n] (Y q a t : ℝ) :
    HasDerivAt (dynamical n d Y q a)
      (dynamical n d Y q a t*((depth n d (coordinate Y q a t):ℂ)*Complex.I)) t := by
  have h : Continuous (fun u => depth n d (coordinate Y q a u)) :=
    (depth_continuous n d).comp (coordinate_continuous Y q a)
  have hd := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable a t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  exact (hd.ofReal_comp.mul_const Complex.I).cexp

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
