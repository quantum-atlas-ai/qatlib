/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentModel
public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentAccumulation
public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.CliffordWalk.Euler

@[expose] public section

/-!
# Exact two-qubit rotation of the coherent bath

The scaled Hamiltonian has scalar square `τ+τ²`. Normalizing it to an
involution permits use of the public Clifford-walk Euler identity.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.MatrixAlgebra.CliffordWalk

/-- The dimensionless operator inside the joint unitary. -/
def scaled (τ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (τ : ℂ) • free + (Real.sqrt τ : ℂ) • coupling

theorem sqrt_sq {τ : ℝ} (hτ : 0 ≤ τ) :
    (Real.sqrt τ : ℂ) ^ 2 = τ := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hτ]

theorem scaled_eq {τ : ℝ} (hτ : 0 < τ) : (τ : ℂ) • model τ = scaled τ := by
  have hn : (Real.sqrt τ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hτ).ne'
  rw [model, smul_add, smul_smul, scaled]
  have he : (τ : ℂ) * (Real.sqrt τ : ℂ)⁻¹ = (Real.sqrt τ : ℂ) := by
    conv_lhs => lhs; rw [← sqrt_sq hτ.le]
    field_simp
  rw [he]

theorem scaled_hermitian (τ : ℝ) : (scaled τ).IsHermitian := by
  unfold scaled Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    free_hermitian.eq, coupling_hermitian.eq]
  simp

theorem free_sq : free * free = 1 := by
  rw [free, ← Matrix.mul_kronecker_mul, Matrix.one_mul, pauliZ_sq, Matrix.one_kronecker_one]

theorem anticommute : free * coupling = -(coupling * free) := by
  rw [free, coupling, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, pauliZ_mul_pauliX, pauliX_mul_pauliZ,
    Matrix.kronecker_smul, Matrix.kronecker_smul, neg_smul, neg_neg]

theorem scaled_sq {τ : ℝ} (hτ : 0 ≤ τ) :
    scaled τ * scaled τ = ((angle τ : ℂ) ^ 2) • 1 := by
  rw [scaled, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, free_sq, coupling_sq, anticommute,
    smul_neg, smul_smul, ← Complex.ofReal_pow, angle_sq hτ, Complex.ofReal_add]
  rw [← sq (Real.sqrt τ : ℂ), sqrt_sq hτ]
  push_cast
  module

/-- Euler identity for a matrix with positive scalar square. -/
theorem rotation {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {r : ℝ}
    (hr : 0 < r) (hA : A * A = (r : ℂ) ^ 2 • 1) :
    NormedSpace.exp ((-Complex.I) • A) =
      (Real.cos r : ℂ) • (1 : Matrix ι ι ℂ) -
      (((Real.sin r / r : ℝ) : ℂ) * Complex.I) • A := by
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let P := (r : ℂ)⁻¹ • A
  have hp : P * P = 1 := by
    unfold P
    rw [Matrix.smul_mul, Matrix.mul_smul, hA, smul_smul, smul_smul]
    rw [show (r : ℂ)⁻¹ * (r : ℂ)⁻¹ * (r : ℂ) ^ 2 = 1 by field_simp, one_smul]
  have he := exp_euler P hp (-r)
  have hs (a : ℝ) (M : Matrix ι ι ℂ) : a • M = (a : ℂ) • M :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) a M
  rw [Real.cos_neg, Real.sin_neg, hs, hs, hs] at he
  unfold P at he
  simp only [Complex.ofReal_neg, smul_smul] at he
  rw [show -(r : ℂ) * (Complex.I * (r : ℂ)⁻¹) = -Complex.I by field_simp] at he
  rw [he, Complex.ofReal_div]
  module

theorem joint {τ : ℝ} (hτ : 0 < τ) :
    NormedSpace.exp ((-(Complex.I * (τ : ℂ))) • model τ) =
      (Real.cos (angle τ) : ℂ) • 1 - ((sinc τ : ℂ) * Complex.I) • scaled τ := by
  rw [← neg_mul, ← smul_smul, scaled_eq hτ]
  exact rotation (angle_pos hτ) (scaled_sq hτ.le)

end Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
