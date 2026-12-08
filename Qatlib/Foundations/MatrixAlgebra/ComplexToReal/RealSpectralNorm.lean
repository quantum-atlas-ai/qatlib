/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# The complex operator norm of a real symmetric matrix

Real orthogonal diagonalization is also a complex unitary diagonalization. Consequently
a real symmetric matrix has the same Euclidean operator norm before and after extending
the scalars to the complex numbers. This identifies real Toeplitz constraints with the
complex operator norms used in the query adversary model.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Foundations.MatrixAlgebra.ComplexToReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem ofReal_map_star (A : Matrix ι ι ℝ) :
    (star A).map Complex.ofRealHom = star (A.map Complex.ofRealHom) := by
  ext i j
  simp [Matrix.star_eq_conjTranspose]

private theorem ofReal_unitary (U : unitary (Matrix ι ι ℝ)) :
    (U.val.map Complex.ofRealHom) ∈ unitary (Matrix ι ι ℂ) := by
  apply Matrix.mem_unitaryGroup_iff'.2
  have h := congrArg (fun A : Matrix ι ι ℝ => A.map Complex.ofRealHom) U.property.1
  simpa only [Matrix.map_mul, ofReal_map_star, Matrix.map_one _ (map_zero _) (map_one _)] using h

/-- Scalar extension from real to complex preserves the Euclidean operator norm of
a real symmetric matrix, including matrices on the zero-dimensional space. -/
theorem norm_complexify_symmetric {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ‖A.map Complex.ofRealHom‖ = ‖A‖ := by
  let U := hA.eigenvectorUnitary
  let V : unitary (Matrix ι ι ℂ) := ⟨U.val.map Complex.ofRealHom, ofReal_unitary U⟩
  have decomp : A = U.val * diagonal hA.eigenvalues * star U.val := hA.spectral_theorem
  have dc : A.map Complex.ofRealHom =
      V.val * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star V.val := by
    have h := congrArg (fun B : Matrix ι ι ℝ => B.map Complex.ofRealHom) decomp
    simpa only [Matrix.map_mul, Matrix.diagonal_map (map_zero Complex.ofRealHom),
      ofReal_map_star, V, Complex.ofRealHom_eq_coe] using h
  calc
    ‖A.map Complex.ofRealHom‖ = ‖fun i => (hA.eigenvalues i : ℂ)‖ := by
      rw [dc, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    _ = ‖hA.eigenvalues‖ := by
      apply le_antisymm
      · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        intro i
        simpa only [Complex.norm_real] using norm_le_pi_norm hA.eigenvalues i
      · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        intro i
        simpa only [Complex.norm_real] using norm_le_pi_norm (fun j => (hA.eigenvalues j : ℂ)) i
    _ = ‖A‖ := by
      conv_rhs => rw [decomp]
      rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
        Matrix.l2_opNorm_diagonal]

end Qatlib.Foundations.MatrixAlgebra.ComplexToReal
