/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Physical
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common radial test state in two physical modes
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Rotation
open Schrodinger
open scoped ContDiff

/-- A nonzero smooth bump applied to squared radius. -/
def bump : ContDiffBump (0:ℝ) := ⟨4,5,by norm_num,by norm_num⟩

/-- The profile viewed as a complex-valued function of one real
variable, independently of direction. -/
def profile (s : ℝ) : ℂ := bump s

/-- Smoothness of the scalar radial profile. -/
theorem profile_smooth : ContDiff ℝ ∞ profile :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff

/-- The radial test function has compact support in configuration
space and therefore defines a Schwartz function. -/
theorem compact : HasCompactSupport (fun x : Configuration 2 => profile (‖x‖^2)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Configuration 2) 3)
  intro x hx
  by_contra h
  have hn : 3 < ‖x‖ := by simpa [Metric.mem_closedBall] using h
  have hz : bump (‖x‖^2) = 0 := bump.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
    change 5 ≤ ‖x‖^2
    nlinarith)
  exact hx (by simp only [profile,hz,Complex.ofReal_zero])

/-- A compactly supported radial Schwartz function of two modes. -/
def radial : Wave 2 :=
  compact.toSchwartzMap (profile_smooth.comp (contDiff_norm_sq ℝ))

/-- Its literal value is the chosen radial profile. -/
theorem radial_eval (x : Configuration 2) : radial x = profile (‖x‖^2) := rfl

/-- Coordinate derivatives are proportional to the corresponding
coordinate with the same scalar for both modes. -/
theorem radial_deriv (i : Fin 2) (x : Configuration 2) :
    derivative i radial x = ((2*x i:ℝ):ℂ) * deriv profile (‖x‖^2) := by
  have hq : HasDerivAt (fun t : ℝ => ‖x+t • unit i‖^2) (2*x i) 0 := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.hasLineDerivAt (unit i)
    have he : inner ℝ x (unit i) = x i := coordinate_eval i x
    rw [two_smul,_root_.add_apply,innerSL_apply_apply,he,← two_mul] at h
    exact h
  have hd := (profile_smooth.differentiable (by simp) (‖x‖^2)).hasDerivAt
  have ha : HasDerivAt profile (deriv profile (‖x‖^2)) (‖x+(0:ℝ) • unit i‖^2) := by
    simpa only [zero_smul,add_zero] using hd
  have hs := ha.scomp 0 hq
  rw [Complex.real_smul] at hs
  exact (line_derivative i radial x).unique hs

/-- Both coordinates are nonzero at a point where the radial
function is exactly one. -/
theorem radial_value :
    ∃ x : Configuration 2, x 0 = 1 ∧ x 1 = 1 ∧ radial x = 1 := by
  let x := (unit 0 + unit 1 : Configuration 2)
  have hu (i : Fin 2) : ‖unit i‖ = 1 := by simp [unit,EuclideanSpace.single,PiLp.norm_single]
  have hn : ‖x‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hu,hu];norm_num)
  have hv : bump (‖x‖^2) = 1 := bump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
    change ‖x‖^2 ≤ 4
    nlinarith [norm_nonneg x])
  refine ⟨x,?_,?_,by rw [radial_eval,profile,hv,Complex.ofReal_one]⟩ <;>
    norm_num [x,← coordinate_eval,coordinate_unit]

end Rotation

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
