/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Bounds

@[expose] public section

/-!
# Cancellation of the mixed drift terms

The left-right terms of the double generator equal twice the quadratic
Euler coefficient. Estimating them separately would lose a full power
of the drift norm in the leading constant.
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


namespace Spec

variable {D m r : ℕ} (S : Spec D m)

theorem cancellation (X : Joint D r) :
    let K := S.drift ⊗ₖ (1 : Operator r)
    let L := S.driftᴴ ⊗ₖ (1 : Operator r)
    let Y := tensorLeft (gain S.jump) X
    tensorLeft S.generator (tensorLeft S.generator X) - (S.quadratic X + S.quadratic X) =
      K * (K * X) + (X * L) * L + (K * Y + Y * L) +
        tensorLeft (gain S.jump) (tensorLeft S.generator X) := by
  dsimp only
  rw [generator_reference,generator_reference]
  simp only [quadratic,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  abel

private theorem cancellation_scalar {x u v s : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v/2 ≤ s) :
    (u*(u*x) + u*(u*x) + (u*(v*x) + u*(v*x)) + v*((2*u+v)*x)) ≤
      (4*s^2 - 2*u^2)*x := by
  have h : (2*u + v)^2 ≤ (2*s)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  nlinarith only [mul_le_mul_of_nonneg_right h hx]

/-- The coefficient 2‖K‖² removed by cancellation supplies the slack
needed for the remaining third-order term. -/
theorem cancellation_bound (X : Joint D r) :
    (tensorLeft S.generator (tensorLeft S.generator X) -
      (S.quadratic X + S.quadratic X)).traceNorm ≤
      (4*S.size^2 - 2*‖S.drift‖^2) * X.traceNorm := by
  rw [S.cancellation X]
  have hu := norm_nonneg S.drift
  have h₁ := left_bound S.drift X
  have h₂ := right_bound S.drift X
  have h₃ := S.gain_bound X
  refine le_trans ((Matrix.traceNorm_add_le _ _).trans (add_le_add
    ((Matrix.traceNorm_add_le _ _).trans (add_le_add
      ((Matrix.traceNorm_add_le _ _).trans (add_le_add
        ((left_bound S.drift _).trans (mul_le_mul_of_nonneg_left h₁ hu))
        ((right_bound S.drift _).trans (mul_le_mul_of_nonneg_left h₂ hu))))
      ((Matrix.traceNorm_add_le _ _).trans (add_le_add
        ((left_bound S.drift _).trans (mul_le_mul_of_nonneg_left h₃ hu))
        ((right_bound S.drift _).trans (mul_le_mul_of_nonneg_left h₃ hu))))))
    ((S.gain_bound _).trans (mul_le_mul_of_nonneg_left (S.generator_raw X) S.rate_nonneg)))) ?_
  exact cancellation_scalar (Matrix.traceNorm_nonneg X) hu S.rate_nonneg S.drift_bound

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
