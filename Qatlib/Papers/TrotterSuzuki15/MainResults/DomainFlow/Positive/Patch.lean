/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A compact cubic perturbation on the two occupied regions
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge.Positive
open UniformSpace (Completion)
open scoped ContDiff

/-- The positive value of the first commutator measurement used
in (4) for this example. -/
def scale : ℝ := 1/1000000

/-- A second smooth cutoff encloses both packets in its plateau. -/
def patch : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩

/-- The old angle with a small compactly supported cubic perturbation. -/
def perturbed (x : ℝ) := angle x + (scale/6)*x^3*patch x

/-- Smoothness is retained on the whole real line. -/
theorem smooth : ContDiff ℝ ∞ perturbed :=
  angle_smooth.add ((contDiff_const.mul (contDiff_id.pow 3)).mul patch.contDiff)

/-- The perturbed angle is still compactly supported. -/
theorem compact : HasCompactSupport perturbed :=
  angle_compact.add patch.hasCompactSupport.mul_left

/-- The phase angle is small uniformly in the spatial variable. -/
theorem small (x : ℝ) : |perturbed x| ≤ 11/1000 := by
  refine (abs_add_le _ _).trans ((add_le_add (angle_small x) ?_).trans
    (by norm_num : (1:ℝ)/100 + 1/1000 ≤ 11/1000))
  by_cases h : dist x 0 < patch.rOut
  · have hx : |x| ≤ 3 := (show |x| < 3 by
      simpa only [patch,Real.dist_eq,sub_zero] using h).le
    rw [abs_mul,abs_of_nonneg patch.nonneg]
    refine (mul_le_of_le_one_right (abs_nonneg _) patch.le_one).trans ?_
    rw [abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ scale/6 by unfold scale; positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 3)
      (show 0 ≤ scale/6 by unfold scale; positivity)).trans (by norm_num [scale])
  rw [patch.zero_of_le_dist (le_of_not_gt h),mul_zero,abs_zero]
  norm_num

/-- At every occupied point the old angle is locally linear,
and the new cutoff is equal to one on a neighborhood. -/
theorem local_form {x : ℝ} (hx : mixed x ≠ 0) :
    |x| < 2 ∧ ∃ a : ℝ, angle =ᶠ[𝓝 x] (fun y => a*y) := by
  by_cases hi : input x = 0
  · have hr : remote x ≠ 0 := by
      intro hr
      exact hx (by rw [mixed,real_eval,add_eval,hi,hr,zero_add,mul_zero])
    have h : |x+1| ≤ 1/300 := by
      have ht := Metric.mem_closedBall.mp (input_inside
        (subset_tsupport _ (show input (x+1) ≠ 0 from hr)))
      simpa only [Real.dist_eq,sub_zero] using ht
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    have ha : 1/100 < |x| := by linarith [neg_le_abs x]
    refine ⟨abs_lt.mpr (by constructor <;> linarith),0,?_⟩
    have ho : {y : ℝ | 1/100 < |y|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds ha
    filter_upwards [ho] with y hy
    have hm : mask.rOut ≤ dist y 0 := by
      rw [Real.dist_eq,sub_zero]
      exact (show 1/100 < |y| from hy).le
    rw [angle,mask.zero_of_le_dist hm,mul_zero,zero_mul]
  have h := Metric.mem_closedBall.mp (input_inside (subset_tsupport _ hi))
  have hm : x ∈ Metric.ball (0:ℝ) mask.rIn :=
    Metric.mem_ball.mpr (h.trans_lt (by norm_num [mask]))
  rw [Real.dist_eq,sub_zero] at h
  refine ⟨by linarith,1,?_⟩
  filter_upwards [mask.eventuallyEq_one_of_mem_ball hm] with y hy
  rw [angle,show mask y = 1 from hy,mul_one,one_mul]

/-- The perturbed angle has the same cubic coefficient on the
neighborhoods of both occupied components. -/
theorem local_cubic {x : ℝ} (hx : mixed x ≠ 0) :
    ∃ a : ℝ, angle =ᶠ[𝓝 x] (fun y => a*y) ∧
      perturbed =ᶠ[𝓝 x] (fun y => a*y + (scale/6)*y^3) := by
  obtain ⟨hr,a,ha⟩ := local_form hx
  have hm : x ∈ Metric.ball (0:ℝ) patch.rIn := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hr
  refine ⟨a,ha,?_⟩
  filter_upwards [ha,patch.eventuallyEq_one_of_mem_ball hm] with y hy he
  rw [perturbed,hy,show patch y = 1 from he,mul_one]

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
