/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Twist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A small gauge with a constant potential on the packet support
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge
open MeasureTheory
open scoped ContDiff



/-- The gauge equals the identity coordinate on a small interval,
and vanishes outside the ball of radius 1/100. -/
def mask : ContDiffBump (0:ℝ) := ⟨1/200,1/100,by norm_num,by norm_num⟩

/-- The phase angle is small everywhere, while its derivative is
exactly one on the inner interval. -/
def angle (x : ℝ) := x * mask x

/-- The gauge is smooth on the entire real line. -/
theorem angle_smooth : ContDiff ℝ ∞ angle := contDiff_id.mul mask.contDiff

/-- Compact support of the gauge angle. -/
theorem angle_compact : HasCompactSupport angle := mask.hasCompactSupport.mul_left

/-- The maximum phase displacement is at most one hundredth. -/
theorem angle_small (x : ℝ) : |angle x| ≤ 1/100 := by
  by_cases hx : dist x 0 < mask.rOut
  · have ha : |x| < 1/100 := by simpa only [Real.dist_eq,sub_zero,mask] using hx
    rw [angle,abs_mul,abs_of_nonneg mask.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) mask.le_one).trans ha.le
  rw [angle,mask.zero_of_le_dist (le_of_not_gt hx),mul_zero,abs_zero]
  norm_num

/-- The gauge derivative is constant on the packet support. -/
theorem flat {x : ℝ} (hx : x ∈ Metric.closedBall (0:ℝ) (1/300)) :
    deriv angle x = 1 := by
  have hm : x ∈ Metric.ball (0:ℝ) mask.rIn :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by norm_num [mask]))
  have hh : angle =ᶠ[𝓝 x] fun y => y := by
    filter_upwards [mask.eventuallyEq_one_of_mem_ball hm] with y hy
    rw [angle,show mask y = 1 from hy,mul_one]
  rw [hh.deriv_eq]
  exact (hasDerivAt_id' x).deriv

/-- The active group that moves in the opposite direction and
accumulates the small phase at the two endpoints. -/
def back : Flow Packet := reverseDrift angle angle_smooth

/-- The exact target has no translation component. -/
def total : Flow Packet :=
  potentialFlow (deriv angle) (angle_smooth.deriv') angle_compact.deriv

/-- The exact generator agrees with the sum of the two active
generators on the entire invariant domain. -/
theorem total_sum : total.gen = drift.gen + back.gen := by
  change total.gen = diff + (total.gen - diff)
  abel

/-- Packets supported within the region of constant potential. -/
def inside (v : Packet) := tsupport v ⊆ Metric.closedBall (0:ℝ) (1/300)

/-- The spatial derivative does not increase the support. -/
theorem inside.diff_mem {v : Packet} (hv : inside v) : inside (diff v) :=
  (tsupport_deriv_subset (f := (v : ℝ → ℂ))).trans hv

/-- Scalar multiplication does not increase the support. -/
theorem inside.scalar {v : Packet} (hv : inside v) (a : ℂ) : inside (a • v) :=
  (tsupport_smul_subset_right (fun _ => a) (v : ℝ → ℂ)).trans hv

/-- At every point in an admissible packet the exact potential is
one wherever its value can be nonzero. -/
theorem inside.unit {v : Packet} (hv : inside v) {x : ℝ} (hx : v x ≠ 0) :
    deriv angle x = 1 :=
  flat (hv (subset_tsupport _ hx))

/-- On the invariant subspace the target generator is i times
the identity. -/
theorem inside.generator {v : Packet} (hv : inside v) :
    total.gen v = Complex.I • v := by
  ext x
  change ((deriv angle x : ℝ) : ℂ) * Complex.I * v x = Complex.I * v x
  by_cases hx : v x = 0
  · simp [hx]
  rw [hv.unit hx,Complex.ofReal_one,one_mul]

/-- The exact evolution stays in the small interval and gains a
constant phase for every real duration. -/
theorem inside.orbit {v : Packet} (hv : inside v) (s : ℝ) :
    total.act s v = Complex.exp ((s:ℂ)*Complex.I) • v := by
  ext x
  change Complex.exp (((s*deriv angle x:ℝ):ℂ)*Complex.I)*v x =
    Complex.exp ((s:ℂ)*Complex.I)*v x
  by_cases hx : v x = 0
  · simp [hx]
  rw [hv.unit hx,mul_one]

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
