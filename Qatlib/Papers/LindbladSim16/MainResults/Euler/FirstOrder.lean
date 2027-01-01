/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Remainder

@[expose] public section

/-!
# Appendix B on all nonnegative times

The uniform estimate comes from channel contraction along the trajectory.
It needs neither a smallness hypothesis nor a power of a single output norm.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Euler

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open MeasureTheory

variable {D m r : ℕ}

namespace Spec

variable (S : Spec D m)

/-- Diamond norm of the generator as a finite real number. -/
def speed := (finiteDiamondNorm S.generator).toReal

theorem speed_nonneg : 0 ≤ S.speed := ENNReal.toReal_nonneg

theorem speed_eq : ENNReal.ofReal S.speed = finiteDiamondNorm S.generator :=
  ENNReal.ofReal_toReal (ne_of_lt (S.generator_diamond.trans_lt ENNReal.ofReal_lt_top))

theorem speed_bound (X : Joint D r) :
    (tensorLeft S.generator X).traceNorm ≤ S.speed * X.traceNorm :=
  (finiteDiamondNorm_le_iff_uniform _ _ _ _ S.speed_nonneg).mp S.speed_eq.ge r X

theorem speed_le : S.speed ≤ 2*S.size := by
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two S.size_nonneg)).mp
    (S.speed_eq.le.trans S.generator_diamond)

theorem trajectory_bound (X : Joint D r) {t : ℝ} (ht : 0 ≤ t) :
    (S.trajectory X t).traceNorm ≤ X.traceNorm := S.flow_contraction ht X

theorem trajectory_change (X : Joint D r) {t : ℝ} (ht : 0 ≤ t) :
    (S.trajectory X t - X).traceNorm ≤ t * (2*S.size * X.traceNorm) := by
  rw [trajectory_integral]
  refine (integral_le ht (S.velocity_continuous X)
    (continuous_const (y := 2*S.size * X.traceNorm)) ?_).trans ?_
  · intro u hu
    exact (S.generator_bound _).trans (mul_le_mul_of_nonneg_left (S.trajectory_bound X hu.1)
      (mul_nonneg zero_le_two S.size_nonneg))
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

/-- Eq. (44) with the stronger coefficient 1/2 and no cutoff on t. -/
theorem first_order_diamond {t : ℝ} (ht : 0 ≤ t) :
    finiteDiamondNorm (S.flow t ht - (LinearMap.id + (t : ℂ) • S.generator)) ≤
      ENNReal.ofReal ((t*S.speed)^2/2) := by
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ (by positivity)).mpr ?_
  intro r X
  rw [diamond_tensorLeft_map_sub,diamond_tensorLeft_add,tensorLeft_smul]
  have h := S.trajectory_remainder X 0 (a := S.speed^2 * X.traceNorm) (b := 0) ht
  simp only [add_zero,smul_zero,mul_zero,sub_zero] at h
  refine (h ?_).trans_eq (by ring)
  intro u hu
  rw [sq,mul_assoc]
  exact (S.speed_bound _).trans (mul_le_mul_of_nonneg_left ((S.speed_bound _).trans
    (mul_le_mul_of_nonneg_left (S.trajectory_bound X hu) S.speed_nonneg)) S.speed_nonneg)

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
