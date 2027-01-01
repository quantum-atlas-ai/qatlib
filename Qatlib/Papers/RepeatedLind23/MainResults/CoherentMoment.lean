/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentRotation
public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentGenerator

@[expose] public section

/-!
# The mixed free-interaction term surviving the partial trace

For this model pure odd powers of the interaction drop out. The quadratic
term has two mixed products. They give the commutator in `increment`, of
order `τ^(3/2)`, in spite of centering in Eq. (9).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The change under the second-order truncation for a single interaction. -/
def increment (τ : ℝ) (X : Operator 2) : Operator 2 :=
  (τ : ℂ) • (pauliZ * X * pauliZ - X) +
  ((τ : ℂ) * (Real.sqrt τ : ℂ) * Complex.I) • (pauliZ * X - X * pauliZ)

theorem first_vanishes (τ : ℝ) (X : Operator 2) :
    (scaled τ * (X ⊗ₖ bath)).traceRight = ((X ⊗ₖ bath) * scaled τ).traceRight := by
  have hc := centred X
  rw [RIBudgets.commutator, Matrix.traceRight_sub, sub_eq_zero] at hc
  rw [scaled, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.traceRight_add, Matrix.traceRight_add]
  simp only [Matrix.traceRight_smul, hc]
  rw [free, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, discard_tensor, discard_tensor, Matrix.trace_mul_comm pauliZ]

private theorem y_bath : pauliY * bath = bath := by
  rw [bath, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, pauliY_sq, add_comm]

theorem mixed_left (X : Operator 2) :
    (free * (X ⊗ₖ bath) * coupling).traceRight = (-Complex.I) • (X * pauliZ) := by
  rw [free, coupling, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
    discard_tensor, Matrix.trace_mul_cycle, pauliX_mul_pauliZ, Matrix.smul_mul, y_bath,
    Matrix.trace_smul, bath_density.2, smul_eq_mul, mul_one]

theorem mixed_right (X : Operator 2) :
    (coupling * (X ⊗ₖ bath) * free).traceRight = Complex.I • (pauliZ * X) := by
  rw [free, coupling, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    discard_tensor, Matrix.trace_mul_cycle, pauliZ_mul_pauliX, Matrix.smul_mul, y_bath,
    Matrix.trace_smul, bath_density.2, smul_eq_mul, mul_one]

theorem sandwich {τ : ℝ} (hτ : 0 ≤ τ) (X : Operator 2) :
    (scaled τ * (X ⊗ₖ bath) * scaled τ).traceRight =
    (angle τ : ℂ) ^ 2 • X + increment τ X := by
  have hf : (free * (X ⊗ₖ bath) * free).traceRight = X := by
    rw [free, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, discard_tensor,
      Matrix.trace_mul_cycle, pauliZ_sq, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
      bath_density.2, one_smul]
  have hc : (coupling * (X ⊗ₖ bath) * coupling).traceRight = pauliZ * X * pauliZ := by
    rw [coupling, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, discard_tensor,
      Matrix.trace_mul_cycle, pauliX_sq, Matrix.one_mul, bath_density.2, one_smul]
  simp only [scaled, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.traceRight_add, Matrix.traceRight_smul, hf, hc, mixed_left, mixed_right, smul_add, smul_smul]
  rw [← sq (Real.sqrt τ : ℂ), sqrt_sq hτ, ← Complex.ofReal_pow, angle_sq hτ, increment]
  push_cast
  module

/-- The centred counterexample also acts on the literal second-order truncation. -/
theorem second_exact {τ : ℝ} (hτ : 0 < τ) (X : Operator 2) :
    secondStep (model τ) bath τ X = X + increment τ X := by
  let M := model τ
  let Y := X ⊗ₖ bath
  have h1 := first_vanishes τ X
  have h2 : (scaled τ * (scaled τ * Y)).traceRight = (angle τ : ℂ) ^ 2 • X := by
    rw [← Matrix.mul_assoc, scaled_sq hτ.le, Matrix.smul_mul, Matrix.one_mul,
      Matrix.traceRight_smul, discard_tensor, bath_density.2, one_smul]
  have h3 : (Y * scaled τ * scaled τ).traceRight = (angle τ : ℂ) ^ 2 • X := by
    rw [Matrix.mul_assoc, scaled_sq hτ.le, Matrix.mul_smul, Matrix.mul_one,
      Matrix.traceRight_smul, discard_tensor, bath_density.2, one_smul]
  have he : secondStep M bath τ X =
      X - Complex.I • (scaled τ * Y - Y * scaled τ).traceRight -
        (1 / 2 : ℂ) • (scaled τ * (scaled τ * Y - Y * scaled τ) -
          (scaled τ * Y - Y * scaled τ) * scaled τ).traceRight := by
    rw [← scaled_eq hτ]
    unfold M Y secondStep RIBudgets.commutator
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.traceRight_smul]
    module
  rw [he, Matrix.traceRight_sub, h1, sub_self, smul_zero, sub_zero, Matrix.mul_sub,
    Matrix.sub_mul, ← Matrix.mul_assoc (scaled τ) Y (scaled τ), Matrix.traceRight_sub,
    Matrix.traceRight_sub, Matrix.traceRight_sub, h2, h3, sandwich hτ.le]
  module

end Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
