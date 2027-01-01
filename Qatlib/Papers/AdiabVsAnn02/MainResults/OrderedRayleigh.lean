/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CoherentState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real Rayleigh quotients for the ordered matrix gap

For the real symmetric matrices used here, a single spectral
decomposition controls normalization, energy and the coefficient
of the last vector in decreasing eigenvalue order. Multiplicities
are retained in the comparison with the preceding eigenvalue.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Unitary Finset Coherent
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The coordinates of a real vector in the orthonormal basis supplied
by the matrix spectral theorem. -/
def coefficients (ha : A.IsHermitian) (x : ι → ℝ) :=
  star (ha.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x

/-- A coordinate is the dot product with the corresponding eigenvector. -/
theorem coefficients_apply (ha : A.IsHermitian) (x : ι → ℝ) (j : ι) :
    coefficients ha x j = (⇑(ha.eigenvectorBasis j)) ⬝ᵥ x := by
  rw [coefficients,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Orthogonal expansion of the norm in the real weight basis. -/
theorem coefficients_norm (ha : A.IsHermitian) (x : ι → ℝ) :
    ∑ j, (coefficients ha x j)^2 = ∑ i, (x i)^2 := by
  simp only [sq]
  change (star (ha.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) ⬝ᵥ coefficients ha x = x ⬝ᵥ x
  let U := (ha.eigenvectorUnitary : Matrix ι ι ℝ)
  have ht : star U *ᵥ x = x ᵥ* U := by
    rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,mulVec_transpose]
  rw [ht,← dotProduct_mulVec,coefficients,mulVec_mulVec]
  unfold U
  rw [ha.eigenvectorUnitary.property.2,one_mulVec]

/-- Orthogonal expansion of the real symmetric quadratic form. -/
theorem coefficients_energy (ha : A.IsHermitian) (x : ι → ℝ) :
    mean x A = ∑ j, (coefficients ha x j)^2 * ha.eigenvalues j := by
  let U := (ha.eigenvectorUnitary : Matrix ι ι ℝ)
  have ht : x ᵥ* U = coefficients ha x := by
    rw [coefficients,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,mulVec_transpose]
  have he : A = U * diagonal ha.eigenvalues * star U := by
    simpa only [conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp]
      using ha.spectral_theorem
  change x ⬝ᵥ (A *ᵥ x) = _
  calc
    _ = x ⬝ᵥ ((U * diagonal ha.eigenvalues * star U) *ᵥ x) := by rw [← he]
    _ = mean (coefficients ha x) (diagonal ha.eigenvalues) := by
      rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,ht]
      rfl
    _ = _ := mean_diag _ _

/-- A vector from this basis is normalized in the unweighted basis. -/
theorem eigenvector_norm (ha : A.IsHermitian) (j : ι) :
    ∑ i, (ha.eigenvectorBasis j i)^2 = 1 := by
  rw [← coefficients_norm ha,coefficients,ha.star_eigenvectorUnitary_mulVec]
  simp [Pi.single_apply]

omit [DecidableEq ι] in
/-- Eigenvalue times the squared norm gives the mean energy of an
eigenvector, here specialized to a normalized vector. -/
theorem mean_of_eigen {x : ι → ℝ} {E : ℝ} (he : A *ᵥ x = E • x)
    (hx : ∑ i, (x i)^2 = 1) : mean x A = E := by
  change x ⬝ᵥ (A *ᵥ x) = _
  rw [he,dotProduct_smul]
  simp only [dotProduct,← sq,hx,smul_eq_mul,mul_one]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
