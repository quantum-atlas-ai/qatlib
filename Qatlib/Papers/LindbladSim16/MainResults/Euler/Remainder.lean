/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Integral
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Bounds
import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# A second-order remainder with a chosen quadratic coefficient

Integrating the acceleration bound twice retains the cancellation
between the exact flow and the Euler quadratic term.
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

theorem acceleration_continuous (X : Joint D r) :
    Continuous (fun t => tensorLeft S.generator (tensorLeft S.generator (S.trajectory X t))) :=
  (extend S.generator).continuous_of_finiteDimensional.comp (S.velocity_continuous X)

private theorem velocity_remainder (X Q : Joint D r) {a b t : ℝ}
    (ht : 0 ≤ t)
    (h : ∀ u : ℝ, 0 ≤ u →
      (tensorLeft S.generator (tensorLeft S.generator (S.trajectory X u)) -
        (Q + Q)).traceNorm ≤ a + u*b) :
    (tensorLeft S.generator (S.trajectory X t) - tensorLeft S.generator X -
      t • (Q + Q)).traceNorm ≤ t*a + t^2 * (b/2) := by
  have hb := integral_le ht ((S.acceleration_continuous X).sub (continuous_const (y := Q+Q)))
    (g := fun u => a + u*b) (by fun_prop) (fun u hu => h u hu.1)
  simp only [Pi.sub_apply] at hb
  rw [intervalIntegral.integral_sub ((S.acceleration_continuous X).intervalIntegrable 0 t)
    intervalIntegrable_const,← S.velocity_integral,intervalIntegral.integral_const,sub_zero,
    intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun x : ℝ => x * b) by fun_prop).intervalIntegrable 0 t),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_mul_const,integral_id] at hb
  exact hb.trans_eq (by ring)

/-- A pointwise affine bound on the acceleration error gives an exact
integrated error at every nonnegative time. -/
theorem trajectory_remainder (X Q : Joint D r) {a b t : ℝ} (ht : 0 ≤ t)
    (h : ∀ u : ℝ, 0 ≤ u →
      (tensorLeft S.generator (tensorLeft S.generator (S.trajectory X u)) -
        (Q + Q)).traceNorm ≤ a + u*b) :
    (S.trajectory X t - (X + (t : ℂ) • tensorLeft S.generator X +
      (t : ℂ)^2 • Q)).traceNorm ≤ t^2/2*a + t^3/6*b := by
  have hv : Continuous (fun u => tensorLeft S.generator (S.trajectory X u) -
      tensorLeft S.generator X) := (S.velocity_continuous X).sub
    (continuous_const (y := tensorLeft S.generator X))
  have hq : Continuous (fun u : ℝ => u • (Q+Q)) := continuous_id.smul continuous_const
  have hb := integral_le ht (hv.sub hq) (g := fun u => u*a + u^2*(b/2)) (by fun_prop)
    (fun _ hu => S.velocity_remainder X Q hu.1 h)
  simp only [Pi.sub_apply] at hb
  rw [intervalIntegral.integral_sub (hv.intervalIntegrable 0 t) (hq.intervalIntegrable 0 t),
    intervalIntegral.integral_sub ((S.velocity_continuous X).intervalIntegrable 0 t)
      intervalIntegrable_const, ← S.trajectory_integral,intervalIntegral.integral_const,sub_zero,
    intervalIntegral.integral_smul_const,integral_id] at hb
  have h1 : Continuous (fun u : ℝ => u*a) := by fun_prop
  have h2 : Continuous (fun u : ℝ => u^2*(b/2)) := by fun_prop
  rw [intervalIntegral.integral_add (h1.intervalIntegrable 0 t) (h2.intervalIntegrable 0 t),
    intervalIntegral.integral_mul_const,integral_id,intervalIntegral.integral_mul_const,
    integral_pow,← two_smul ℝ Q,smul_smul,
    show (t^2 - (0:ℝ)^2)/2*2 = t^2 by ring] at hb
  have hs (c : ℝ) (Y : Joint D r) : (c : ℂ) • Y = c • Y :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) c Y).symm
  rw [sub_add_eq_sub_sub,sub_add_eq_sub_sub,hs,← Complex.ofReal_pow,hs]
  exact hb.trans_eq (by norm_num; ring)

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
