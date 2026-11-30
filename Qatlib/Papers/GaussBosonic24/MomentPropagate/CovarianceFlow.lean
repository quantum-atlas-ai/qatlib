/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Symplectic and covariance propagation

[BartheEtAl2025], Appendix A.1 of [arXiv:2407.06290v1](https://arxiv.org/abs/2407.06290v1),
propagates quadrature moments with the exponential of a symplectic generator.
For a real symmetric quadratic form and a skew symplectic form we verify the
symplectic identity. The passive and pure pairing cases simplify covariance
congruence to similarity and to a symmetric sandwich, respectively. These are
finite real matrix results, starting with the quadratic generator and moment
data. The derivation from unbounded operators and their common domains is
outside this model.
-/

@[expose] public section

set_option autoImplicit false

open Matrix NormedSpace
open scoped Matrix

namespace Qatlib.Papers.GaussBosonic24.MomentPropagate

variable {ι : Type*} [Fintype ι]

/-- The first-moment propagator synthesized from the skew form `Ω` and quadratic form `K`. -/
noncomputable def momentPropagator [DecidableEq ι] (Ω K : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  exp (t • (Ω * K))

/-- The transpose of the scaled generator is `-t K Ω` for symmetric `K` and skew `Ω`. -/
private theorem generator_transpose {Ω K : Matrix ι ι ℝ}
    (hΩ : Ωᵀ = -Ω) (hK : Kᵀ = K) (t : ℝ) :
    (t • (Ω * K))ᵀ = -(t • (K * Ω)) := by
  rw [transpose_smul, transpose_mul, hΩ, hK, mul_neg, smul_neg]

variable [DecidableEq ι]

open scoped Matrix.Norms.Operator in
/-- The exponential of `Ω K` preserves the skew form in the convention
`S Ω Sᵀ = Ω` of Appendix A.1. The identity holds for every evolution time. -/
theorem moment_propagator_symplectic {Ω K : Matrix ι ι ℝ}
    (hΩ : Ωᵀ = -Ω) (hK : Kᵀ = K) (t : ℝ) :
    momentPropagator Ω K t * Ω * (momentPropagator Ω K t)ᵀ = Ω := by
  have h : SemiconjBy Ω (-(t • (K * Ω))) (-(t • (Ω * K))) := by
    simp only [SemiconjBy, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  simpa only [momentPropagator, ← Matrix.exp_transpose, generator_transpose hΩ hK,
    neg_neg] using! h.exp_neg_mul_mul_exp_eq_self

/-- For a passive generator the covariance congruence is a similarity, and the
physical covariance trace is independent of the propagation time. -/
theorem passive_covariance_similarity {Ω K : Matrix ι ι ℝ}
    (hΩ : Ωᵀ = -Ω) (hK : Kᵀ = K) (hcomm : Ω * K = K * Ω)
    (σ : Matrix ι ι ℝ) (t : ℝ) :
    let S := momentPropagator Ω K t
    S * σ * Sᵀ = S * σ * S⁻¹ ∧ trace (S * σ * Sᵀ) = trace σ := by
  let S := momentPropagator Ω K t
  have htranspose : Sᵀ = S⁻¹ := by
    dsimp only [S]
    rw [momentPropagator, ← Matrix.exp_transpose, generator_transpose hΩ hK, ← hcomm,
      Matrix.exp_neg]
  have hunit : IsUnit S := Matrix.isUnit_exp (t • (Ω * K))
  change S * σ * Sᵀ = S * σ * S⁻¹ ∧ trace (S * σ * Sᵀ) = trace σ
  rw [htranspose]
  refine ⟨rfl, ?_⟩
  rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul S
    ((Matrix.isUnit_iff_isUnit_det S).mp hunit), one_mul]

/-- For a pure pairing generator the exponential is symmetric, so the same
propagator acts on both sides of the initial covariance. -/
theorem pairing_covariance_sandwich {Ω K : Matrix ι ι ℝ}
    (hΩ : Ωᵀ = -Ω) (hK : Kᵀ = K) (hanti : K * Ω = -(Ω * K))
    (σ : Matrix ι ι ℝ) (t : ℝ) :
    let S := momentPropagator Ω K t
    S * σ * Sᵀ = S * σ * S := by
  dsimp only [momentPropagator]
  rw [← Matrix.exp_transpose, generator_transpose hΩ hK, hanti, smul_neg, neg_neg]

end Qatlib.Papers.GaussBosonic24.MomentPropagate
