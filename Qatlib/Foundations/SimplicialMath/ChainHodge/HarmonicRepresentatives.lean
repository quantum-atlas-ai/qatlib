/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Harmonic representatives in finite real chain complexes

For consecutive boundaries `B` and `A` with `A.comp B = 0`, the quotient of cycles
by boundaries is linearly equivalent to the kernel of `B B* + A* A`. The equivalence
uses the orthogonal complement of the boundaries within the cycles, with the inherited
inner product. In orthonormal coordinates the adjoints are matrix transposes as in
[Hayakawa2021], Claim 1, and the kernel describes the harmonic representatives of
[McArdleGilyenBerta2022], Appendix A, Equations (16) and (17).
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Qatlib.Foundations.SimplicialMath.ChainHodge

variable {U V W : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Boundaries as a subspace of the cycles. When `A.comp B = 0`, this contains
the entire range of `B`, viewed inside the cycle space. -/
def cycleBoundaries (A : V →ₗ[ℝ] W) (B : U →ₗ[ℝ] V) : Submodule ℝ A.ker :=
  B.range.comap A.ker.subtype

/-- The degreewise Laplacian formed from the two boundary operators and their adjoints. -/
noncomputable def chainLaplacian (A : V →ₗ[ℝ] W) (B : U →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  B.comp B.adjoint + A.adjoint.comp A

/-- Over the real field the adjoint of a matrix's Euclidean linear map is the
linear map of its transpose. -/
private theorem toEuclideanLin_adjoint_eq_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ) :
    M.toEuclideanLin.adjoint = M.transpose.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- In the standard orthonormal bases the chain Laplacian has matrix
`B * B.transpose + A.transpose * A`. -/
theorem chainLaplacian_toEuclideanLin {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    chainLaplacian A.toEuclideanLin B.toEuclideanLin =
      (B * B.transpose + A.transpose * A).toEuclideanLin := by
  rw [chainLaplacian, toEuclideanLin_adjoint_eq_transpose A,
    toEuclideanLin_adjoint_eq_transpose B, map_add]
  change _ = Matrix.toLpLin 2 2 (B * B.transpose) + Matrix.toLpLin 2 2 (A.transpose * A)
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]

/-- The quadratic form of the chain Laplacian is the sum of two squared norms. -/
theorem inner_chainLaplacian (A : V →ₗ[ℝ] W) (B : U →ₗ[ℝ] V) (x : V) :
    ⟪x, chainLaplacian A B x⟫_ℝ = ‖B.adjoint x‖ ^ 2 + ‖A x‖ ^ 2 := by
  have hB := LinearMap.adjoint_inner_right B.adjoint x (B.adjoint x)
  rw [LinearMap.adjoint_adjoint, real_inner_self_eq_norm_sq] at hB
  have hA := LinearMap.adjoint_inner_right A x (A x)
  rw [real_inner_self_eq_norm_sq] at hA
  show ⟪x, B (B.adjoint x) + A.adjoint (A x)⟫_ℝ = _
  rw [inner_add_right]
  linarith [hB, hA, real_inner_comm (B (B.adjoint x)) x, real_inner_comm x (A.adjoint (A x))]

/-- A harmonic chain is a cycle orthogonal to all boundaries. This kernel formula
holds for any two adjacent linear maps, independently of the chain condition. -/
theorem ker_chainLaplacian (A : V →ₗ[ℝ] W) (B : U →ₗ[ℝ] V) :
    (chainLaplacian A B).ker = A.ker ⊓ B.rangeᗮ := by
  rw [LinearMap.orthogonal_range]
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · intro hx
    have h := inner_chainLaplacian A B x
    rw [hx, inner_zero_right] at h
    have h₁ : ‖B.adjoint x‖ = 0 := sq_eq_zero_iff.mp (by
      linarith only [h, sq_nonneg ‖B.adjoint x‖, sq_nonneg ‖A x‖])
    have h₂ : ‖A x‖ = 0 := sq_eq_zero_iff.mp (by
      linarith only [h, sq_nonneg ‖B.adjoint x‖, sq_nonneg ‖A x‖])
    exact ⟨norm_eq_zero.mp h₂, norm_eq_zero.mp h₁⟩
  · rintro ⟨hx, hy⟩
    simp [chainLaplacian, hx, hy]

/-- If two consecutive boundaries compose to zero, the homology quotient is
linearly equivalent to the Laplacian kernel via the orthogonal representative of a class. -/
noncomputable def homologyEquivHarmonic (A : V →ₗ[ℝ] W) (B : U →ₗ[ℝ] V)
    (h : A.comp B = 0) : (A.ker ⧸ cycleBoundaries A B) ≃ₗ[ℝ] (chainLaplacian A B).ker := by
  have hBA := LinearMap.range_le_ker_iff.mpr h
  let _ : CompleteSpace (cycleBoundaries A B) := FiniteDimensional.complete ℝ _
  have hquot : (A.ker ⧸ cycleBoundaries A B) ≃ₗ[ℝ] (cycleBoundaries A B)ᗮ :=
    (cycleBoundaries A B).quotientEquivOfIsCompl _ (cycleBoundaries A B).isCompl_orthogonal
  have ho : (cycleBoundaries A B)ᗮ = (B.rangeᗮ).comap A.ker.subtype := by
    exact (Submodule.comap_orthogonal_of_le (K := B.range) (f := A.ker.subtypeₗᵢ)
      (by simpa using hBA)).symm
  have hmem : ∀ y : ↥(A.ker), y ∈ (cycleBoundaries A B)ᗮ → A.ker.subtype y ∈ B.rangeᗮ := by
    intro y hy
    rw [ho] at hy
    exact Submodule.mem_comap.mp hy
  let f : ↥(cycleBoundaries A B)ᗮ →ₗ[ℝ] ↥(chainLaplacian A B).ker :=
    LinearMap.codRestrict _ (A.ker.subtype.comp ((cycleBoundaries A B)ᗮ).subtype)
      (fun x ↦ by
        rw [ker_chainLaplacian]
        exact ⟨x.val.property, hmem _ x.property⟩)
  let g : ↥(chainLaplacian A B).ker →ₗ[ℝ] ↥(cycleBoundaries A B)ᗮ :=
    LinearMap.codRestrict _ (Submodule.inclusion
      (show (chainLaplacian A B).ker ≤ A.ker by rw [ker_chainLaplacian]; exact inf_le_left))
      (fun x ↦ by
        rw [ho]
        exact (show (x : V) ∈ A.ker ⊓ B.rangeᗮ by
          rw [← ker_chainLaplacian]; exact x.property).2)
  have hgf : ∀ x, g (f x) = x := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    rfl
  have hfg : ∀ y, f (g y) = y := by
    intro y
    apply Subtype.ext
    rfl
  have hker : ↥(cycleBoundaries A B)ᗮ ≃ₗ[ℝ] ↥(chainLaplacian A B).ker :=
    LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf)
  exact hquot.trans hker

/-- The dimension of ordinary homology equals the nullity of the chain Laplacian. -/
theorem finrank_homology_eq_nullity (A : V →ₗ[ℝ] W) (B : U →ₗ[ℝ] V)
    (h : A.comp B = 0) :
    Module.finrank ℝ (A.ker ⧸ cycleBoundaries A B) =
      Module.finrank ℝ (chainLaplacian A B).ker :=
  (homologyEquivHarmonic A B h).finrank_eq

end Qatlib.Foundations.SimplicialMath.ChainHodge
