/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Norm

/-!
# Realification and mode readout

In [BartheEtAl2025], Appendix D.1 and D.3 of [arXiv:2407.06290v1](https://arxiv.org/abs/2407.06290v1),
two quadratures represent a complex amplitude. Realification intertwines complex
matrix action with real block action, takes unitaries to orthogonal matrices, and
recovers each mode weight by summing the weights of the two quadratures. The results
are finite-dimensional and concern the encoding and its readout weights. Gate synthesis,
optical state preparation, and photon-counting statistics are outside this model.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace Qatlib.Papers.GaussBosonic24.GateUniversal

variable {ι κ τ : Type*}

/-- Split a complex amplitude vector into its position and momentum sectors. -/
def realifyVector (v : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i => (v i).re) (fun i => (v i).im)

/-- The real block matrix of a complex matrix, in position-then-momentum order. -/
def realifyMatrix (A : Matrix ι κ ℂ) : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ :=
  fromBlocks (fun i j => (A i j).re) (fun i j => -(A i j).im)
    (fun i j => (A i j).im) (fun i j => (A i j).re)

/-- Realification intertwines matrix action on every complex input vector. -/
theorem realify_mulVec [Fintype κ] (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    realifyVector (A *ᵥ v) = realifyMatrix A *ᵥ realifyVector v := by
  ext (i | i) <;>
    simp [realifyVector, realifyMatrix, fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]

/-- The real block matrix of a product is the product of the real block matrices. -/
private theorem realify_mul [Fintype κ] (A : Matrix ι κ ℂ) (B : Matrix κ τ ℂ) :
    realifyMatrix (A * B) = realifyMatrix A * realifyMatrix B := by
  ext (i | i) (j | j) <;>
    simp [realifyMatrix, fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
      Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]

/-- Taking the complex adjoint becomes taking the real transpose. -/
private theorem realify_adjoint (A : Matrix ι κ ℂ) :
    realifyMatrix Aᴴ = (realifyMatrix A)ᵀ := by
  ext (i | i) (j | j) <;> simp [realifyMatrix, fromBlocks]

/-- The complex identity acts as the identity on both real sectors. -/
private theorem realify_one [DecidableEq ι] :
    realifyMatrix (1 : Matrix ι ι ℂ) = 1 := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [realifyMatrix, fromBlocks, Matrix.one_apply, hij]

/-- A complex unitary acts by an orthogonal matrix on the two quadrature sectors. -/
theorem realify_orthogonal [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (realifyMatrix U)ᵀ * realifyMatrix U = 1 ∧ realifyMatrix U * (realifyMatrix U)ᵀ = 1 := by
  obtain ⟨hleft, hright⟩ := Unitary.mem_iff.mp hU
  rw [← realify_adjoint, ← realify_mul, ← realify_mul]
  change realifyMatrix (star U * U) = 1 ∧ realifyMatrix (U * star U) = 1
  rw [hleft, hright, realify_one]
  exact ⟨rfl, rfl⟩

/-- Each register probability is the sum over the two quadratures. For arbitrary
amplitudes the same identity gives equality of the full Euclidean norms. -/
theorem realify_mode_weights [Fintype ι] (v : ι → ℂ) :
    (∀ i, realifyVector v (Sum.inl i) ^ 2 + realifyVector v (Sum.inr i) ^ 2 = ‖v i‖ ^ 2) ∧
      ‖(WithLp.toLp 2 (realifyVector v) : EuclideanSpace ℝ (ι ⊕ ι))‖ =
        ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  have hweight (i : ι) :
      (v i).re ^ 2 + (v i).im ^ 2 = ‖v i‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  refine ⟨hweight, ?_⟩
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs,
    Fintype.sum_sum_type, realifyVector, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  simp only [hweight]

end Qatlib.Papers.GaussBosonic24.GateUniversal
