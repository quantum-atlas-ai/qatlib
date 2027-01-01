/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionGenerator
import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupKmsMixing

@[expose] public section

/-!
# A second-order semigroup estimate in the paper's norm

Integrating the GKSL trajectory twice gives the factor `1/2` without a
small-time cutoff or a dimension-dependent norm comparison.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Collision

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open MeasureTheory

variable {D : ℕ}

private theorem deriv_cont (G : GKSL D) (X : Operator D) :
    Continuous (fun u : ℝ => lindbladMap G (lindbladSemigroup G u X)) := by
  have hc : Continuous (fun u : ℝ => lindbladSemigroup G u X) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_lindbladSemigroup G X u).continuousAt
  exact (lindbladMap G).continuous_of_finiteDimensional.comp hc

theorem flow_integral (G : GKSL D) (X : Operator D) (t : ℝ) :
    lindbladSemigroup G t X - X = ∫ u in (0 : ℝ)..t,
      lindbladMap G (lindbladSemigroup G u X) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => lindbladSemigroup G u X)
    (fun u _ => hasDerivAt_lindbladSemigroup G X u)
    ((deriv_cont G X).intervalIntegrable 0 t)
  rw [lindbladSemigroup_zero_apply] at h
  exact h.symm

theorem flow_change (G : GKSL D) (X : Operator D) {t : ℝ} (ht : 0 ≤ t) :
    (lindbladSemigroup G t X - X).traceNorm ≤ t * lindbladOneNorm G * X.traceNorm := by
  rw [flow_integral]
  refine le_trans (integral_le ht (deriv_cont G X)
    (continuous_const (y := lindbladOneNorm G * X.traceNorm)) ?_) ?_
  · intro u hu
    exact (generator_bound G _).trans (mul_le_mul_of_nonneg_left
      (flow_le G hu.1 X) (generator_nonneg G))
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc]

theorem flow_remainder (G : GKSL D) (X : Operator D) {t : ℝ} (ht : 0 ≤ t) :
    (lindbladSemigroup G t X - (X + (t : ℂ) • lindbladMap G X)).traceNorm ≤
      t ^ 2 * (lindbladOneNorm G) ^ 2 / 2 * X.traceNorm := by
  have he : lindbladSemigroup G t X - (X + (t : ℂ) • lindbladMap G X) =
      ∫ u in (0 : ℝ)..t,
        (lindbladMap G (lindbladSemigroup G u X) - lindbladMap G X) := by
    rw [intervalIntegral.integral_sub ((deriv_cont G X).intervalIntegrable 0 t)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, ← flow_integral,
      sub_add_eq_sub_sub]
    exact congrArg (fun z => lindbladSemigroup G t X - X - z)
      (RCLike.real_smul_eq_coe_smul (K := ℂ) t (lindbladMap G X)).symm
  rw [he]
  let c := (lindbladOneNorm G) ^ 2 * X.traceNorm
  refine le_trans (integral_le ht ((deriv_cont G X).sub continuous_const)
    (g := fun u => u * c) (by fun_prop) ?_) ?_
  · intro u hu
    rw [← map_sub]
    refine (generator_bound G _).trans ((mul_le_mul_of_nonneg_left
      (flow_change G X hu.1) (generator_nonneg G)).trans ?_)
    unfold c
    exact le_of_eq (by ring)
  · rw [intervalIntegral.integral_mul_const, integral_id]
    unfold c
    exact le_of_eq (by ring)

end Qatlib.Papers.RepeatedLind23.MainResults.Collision
