/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalParity

@[expose] public section

/-!
# Second-order evolution, before and after the coupling substitution

The identities retain the free-system curvature and distinguish the
`τ²g²` coefficient in Appendix A from the limiting coefficient `τ`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

variable {D : ℕ}

/-- Free-system generator of a single collision. -/
def drift (H X : Operator D) : Operator D :=
  (-Complex.I) • RIBudgets.commutator H X

/-- Dissipative part of Eq. (12). -/
def noise (V : Operator D) (p : ℝ) (X : Operator D) : Operator D :=
  (-1 / 2 : ℂ) • (commutator (interaction V)
    (commutator (interaction V) (X ⊗ₖ state p))).traceRight

/-- Generator contribution at limiting coupling. -/
def generator (H V : Operator D) (p : ℝ) (X : Operator D) : Operator D :=
  drift H X + noise V p X

/-- Deterministic second-order term for the free system. -/
def curvature (H X : Operator D) : Operator D :=
  (-1 / 2 : ℂ) • commutator H (commutator H X)

theorem centred (V X : Operator D) (p : ℝ) :
    (commutator (interaction V) (X ⊗ₖ state p)).traceRight = 0 :=
  odd_power V X p 1 odd_one

section Algebra

variable {ι : Type} [Fintype ι] (A B Y : Matrix ι ι ℂ) (z : ℂ)

theorem bracket_sum :
    commutator (A + z • B) Y = commutator A Y + z • commutator B Y := by
  simp only [RIBudgets.commutator, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_sub]
  abel

theorem bracket_image :
    commutator A (B + z • Y) = commutator A B + z • commutator A Y := by
  simp only [RIBudgets.commutator, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_sub]
  abel

end Algebra

theorem first (H V X : Operator D) (ω p g : ℝ) :
    (commutator (joint H V ω g) (X ⊗ₖ state p)).traceRight = commutator H X := by
  rw [joint, bracket_sum, free_action, Matrix.traceRight_add, discard, Matrix.traceRight_smul,
    centred, state_trace, one_smul, smul_zero, add_zero]

theorem second (H V X : Operator D) (ω p g : ℝ) :
    (commutator (joint H V ω g)
      (commutator (joint H V ω g) (X ⊗ₖ state p))).traceRight =
      commutator H (commutator H X) +
        (g : ℂ) ^ 2 • (commutator (interaction V)
          (commutator (interaction V) (X ⊗ₖ state p))).traceRight := by
  rw [joint, bracket_sum, bracket_sum, bracket_image, bracket_image]
  simp only [Matrix.traceRight_add, Matrix.traceRight_smul, (mixed H V X ω p).1,
    (mixed H V X ω p).2, smul_zero, add_zero, zero_add, smul_smul]
  rw [free_action, free_action, discard, state_trace, one_smul, sq]

/-- The literal second-order truncation for unrestricted real coupling. -/
theorem second_general (H V X : Operator D) (ω p g τ : ℝ) :
    secondStep (joint H V ω g) (state p) τ X =
      X + (τ : ℂ) • drift H X +
        (τ : ℂ) ^ 2 • curvature H X + ((τ : ℂ) ^ 2 * (g : ℂ) ^ 2) • noise V p X := by
  rw [secondStep, first, second, drift, curvature, noise]
  module

theorem limiting_coefficient {τ : ℝ} (hτ : 0 < τ) :
    (τ : ℂ) ^ 2 * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 = τ := by
  have he : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  rw [Complex.ofReal_inv, inv_pow, ← Complex.ofReal_pow (Real.sqrt τ), Real.sq_sqrt hτ.le]
  field_simp

/-- Exact residual of the truncation from a single Euler step. -/
theorem second_limiting (H V X : Operator D) (ω p : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    secondStep (limiting H V ω τ) (state p) τ X =
      X + (τ : ℂ) • generator H V p X + (τ : ℂ) ^ 2 • curvature H X := by
  rw [limiting, second_general, limiting_coefficient hτ, generator]
  module

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
