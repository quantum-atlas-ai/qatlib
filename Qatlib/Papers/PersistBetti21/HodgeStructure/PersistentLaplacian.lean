/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Hodge theory for the persistent Laplacian

For [PersistBetti21], Theorems 1 and 2 and Section 2, write the upper boundary of
the larger complex as two row maps `B` and `C`. The rows of `B` correspond to
simplices in the smaller complex, and those of `C` to the remaining simplices.
All chain spaces are finite-dimensional real inner product spaces. In simplex
coordinates the oriented simplex basis is orthonormal.

Restricting the upper boundary to `ker C` gives the persistent boundary. Its
Gram operator gives the upper term of the Laplacian and is the Schur complement
of the complementary Gram block. The homology quotient of the smaller cycles
by these persistent boundaries is isomorphic to the harmonic subspace.
The boundary maps and the chain condition are input data at a fixed degree.
For a uniform mixture in any orthonormal basis, the ideal kernel measurement
returns the normalized dimension of the homology quotient as in Section 4.2.

[arXiv:2111.00433v2](https://arxiv.org/abs/2111.00433v2)
-/

@[expose] public section

noncomputable section

namespace Qatlib.Papers.PersistBetti21.HodgeStructure.PersistentLaplacian

open scoped BigOperators InnerProductSpace
open LinearMap

variable {U V W Z : Type*}
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The upper boundary in the smaller chain space, restricted to chains whose
boundary has zero component in the complementary rows. -/
def persistentBoundary (B : W →ₗ[ℝ] U) (C : W →ₗ[ℝ] V) : C.ker →ₗ[ℝ] U :=
  B.domRestrict C.ker

/-- The persistent Laplacian is the sum of the upper Gram term and the lower
Gram term, with the upper boundary defined on the subspace `ker C`. -/
def persistentLaplacian (A : U →ₗ[ℝ] Z) (B : W →ₗ[ℝ] U) (C : W →ₗ[ℝ] V) : U →ₗ[ℝ] U :=
  let D := persistentBoundary B C
  D ∘ₗ D.adjoint + A.adjoint ∘ₗ A

/-- The quadratic form of the persistent Laplacian is the sum of two squared
Hilbert norms, using the induced inner product on the restricted chain space. -/
theorem inner_persistent_laplacian (A : U →ₗ[ℝ] Z) (B : W →ₗ[ℝ] U) (C : W →ₗ[ℝ] V)
    (x : U) :
    ⟪x, persistentLaplacian A B C x⟫_ℝ =
      ‖(persistentBoundary B C).adjoint x‖ ^ 2 + ‖A x‖ ^ 2 := by
  simp only [persistentLaplacian, LinearMap.add_apply, comp_apply, inner_add_right]
  rw [adjoint_inner_right (A := A), ← adjoint_inner_left (A := persistentBoundary B C)]
  simp only [real_inner_self_eq_norm_sq]

/-- Harmonic chains are the smaller cycles orthogonal to the boundaries of
larger chains whose boundary lies entirely in the smaller chain space. -/
theorem ker_persistent_laplacian (A : U →ₗ[ℝ] Z) (B : W →ₗ[ℝ] U) (C : W →ₗ[ℝ] V) :
    (persistentLaplacian A B C).ker = A.ker ⊓ (persistentBoundary B C).rangeᗮ := by
  rw [orthogonal_range]
  ext x
  simp only [Submodule.mem_inf, mem_ker]
  constructor
  · intro hx
    have h := (inner_persistent_laplacian A B C x).symm
    rw [hx, inner_zero_right, add_eq_zero_iff_of_nonneg
      (sq_nonneg _) (sq_nonneg _)] at h
    simpa [and_comm] using h
  · rintro ⟨hA, hD⟩
    simp [persistentLaplacian, hA, hD]

/-- The persistent homology quotient, represented by the cycles of the smaller
complex modulo the boundaries among those cycles coming from the larger complex. -/
abbrev PersistentHomology (A : U →ₗ[ℝ] Z) (B : W →ₗ[ℝ] U) (C : W →ₗ[ℝ] V) :=
  A.ker ⧸ (persistentBoundary B C).range.comap A.ker.subtype

/-- The Hodge isomorphism for the persistent chain segment. The chain condition
puts the image of the restricted boundary inside the smaller cycle space. -/
def persistentHomologyEquivKernel (A : U →ₗ[ℝ] Z) (B : W →ₗ[ℝ] U) (C : W →ₗ[ℝ] V)
    (hchain : A ∘ₗ persistentBoundary B C = 0) :
    PersistentHomology A B C ≃ₗ[ℝ] (persistentLaplacian A B C).ker := by
  let S := (persistentBoundary B C).range
  let T := S.comap A.ker.subtype
  have hS : S ≤ A.ker := by
    rintro _ ⟨y, rfl⟩
    exact LinearMap.congr_fun hchain y
  have hle : (persistentLaplacian A B C).ker ≤ A.ker := by
    rw [ker_persistent_laplacian]
    exact inf_le_left
  have hT : Tᗮ = (persistentLaplacian A B C).ker.comap A.ker.subtype := by
    rw [ker_persistent_laplacian]
    ext x
    change x ∈ Tᗮ ↔ (x : U) ∈ A.ker ⊓ Sᗮ
    rw [Submodule.mem_inf, and_iff_right x.property, Submodule.mem_orthogonal,
      Submodule.mem_orthogonal]
    exact ⟨fun h y hy => h ⟨y, hS hy⟩ hy, fun h y hy => h y hy⟩
  exact (T.quotientEquivOfIsCompl Tᗮ T.isCompl_orthogonal).trans
    ((LinearEquiv.ofEq _ _ hT).trans (Submodule.comapSubtypeEquivOfLe hle))

/-- The nullity of the persistent Laplacian equals the dimension of the persistent
homology quotient for the given chain segment ([PersistBetti21], Theorem 1). -/
theorem finrank_ker_persistent_laplacian (A : U →ₗ[ℝ] Z) (B : W →ₗ[ℝ] U) (C : W →ₗ[ℝ] V)
    (hchain : A ∘ₗ persistentBoundary B C = 0) :
    Module.finrank ℝ (persistentLaplacian A B C).ker =
      Module.finrank ℝ (PersistentHomology A B C) :=
  (persistentHomologyEquivKernel A B C hchain).finrank_eq.symm

/-- Nullity equals the rank of the smaller cycles in the larger boundary quotient.
The map embeds a smaller cycle as `(x, 0)` and takes its class modulo the image
of the full upper boundary `(B, C)`. For a simplicial pair this image is the
image of the induced map on homology ([PersistBetti21], Theorem 1). -/
theorem finrank_ker_eq_rank_cycle_image (A : U →ₗ[ℝ] Z) (B : W →ₗ[ℝ] U)
    (C : W →ₗ[ℝ] V) (hchain : A ∘ₗ persistentBoundary B C = 0) :
    Module.finrank ℝ (persistentLaplacian A B C).ker =
      Module.finrank ℝ ((B.prod C).range.mkQ ∘ₗ
        LinearMap.inl ℝ U V ∘ₗ A.ker.subtype).range := by
  let f := (B.prod C).range.mkQ ∘ₗ LinearMap.inl ℝ U V ∘ₗ A.ker.subtype
  have hker : f.ker = (persistentBoundary B C).range.comap A.ker.subtype := by
    ext x
    change f x = 0 ↔ (x : U) ∈ (persistentBoundary B C).range
    change (B.prod C).range.mkQ ((x : U), 0) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨⟨y, congrArg Prod.snd hy⟩, congrArg Prod.fst hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, Prod.ext hy y.property⟩
  rw [finrank_ker_persistent_laplacian A B C hchain]
  change Module.finrank ℝ (PersistentHomology A B C) = Module.finrank ℝ f.range
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans f.quotKerEquivRange).finrank_eq

/-- The upper persistent Laplacian is the generalized Schur complement of the
complementary Gram block `C C†` ([PersistBetti21], Theorem 2). The Moore–Penrose
inverse satisfies the inner inverse identity used here. This identity alone
suffices for the Schur expression, including when the block is singular. -/
theorem persistent_up_eq_schur_complement [FiniteDimensional ℝ V] (B : W →ₗ[ℝ] U) (C : W →ₗ[ℝ] V)
    (X : V →ₗ[ℝ] V)
    (hX : (C ∘ₗ C.adjoint) ∘ₗ X ∘ₗ (C ∘ₗ C.adjoint) = C ∘ₗ C.adjoint) :
    persistentBoundary B C ∘ₗ (persistentBoundary B C).adjoint =
      B ∘ₗ B.adjoint - (B ∘ₗ C.adjoint) ∘ₗ X ∘ₗ (C ∘ₗ B.adjoint) := by
  have hProj : ∀ y : W, (C.ker.starProjection y : W) = y - C.adjoint (X (C y)) := by
    intro y
    have hy : C y ∈ (C ∘ₗ C.adjoint).range := by
      rw [C.range_self_comp_adjoint]
      exact mem_range_self C y
    obtain ⟨v, hv⟩ := hy
    have hEq : C (C.adjoint (X (C y))) = C y := by
      have h := LinearMap.congr_fun hX v
      change C (C.adjoint (X (C (C.adjoint v)))) = C (C.adjoint v) at h
      change C (C.adjoint v) = C y at hv
      rwa [hv] at h
    have hker : y - C.adjoint (X (C y)) ∈ C.ker := by
      simp [hEq]
    have horth : C.adjoint (X (C y)) ∈ C.kerᗮ := by
      rw [C.orthogonal_ker]
      exact mem_range_self _ _
    exact Submodule.eq_starProjection_of_mem_orthogonal' hker horth (sub_add_cancel _ _).symm
  have hAdj : (C.ker.subtype : C.ker →ₗ[ℝ] W).adjoint =
      C.ker.orthogonalProjectionOnto.toLinearMap := by
    change C.ker.subtypeL.toLinearMap.adjoint = _
    rw [ContinuousLinearMap.adjoint_toLinearMap, Submodule.adjoint_subtypeL]
  change (B ∘ₗ C.ker.subtype) ∘ₗ (B ∘ₗ C.ker.subtype).adjoint = _
  rw [adjoint_comp, hAdj]
  ext x
  change B (C.ker.starProjection (B.adjoint x)) =
    B (B.adjoint x) - B (C.adjoint (X (C (B.adjoint x))))
  rw [hProj, map_sub]

/-- With a nonempty orthonormal basis, the uniform average of the squared
kernel-projection norms is the normalized persistent Betti number. The trace
calculation is basis-independent ([PersistBetti21], Sections 4.2 and 4.4). -/
theorem uniform_kernel_readout_eq_normalized_betti {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : U →ₗ[ℝ] Z) (B : W →ₗ[ℝ] U) (C : W →ₗ[ℝ] V)
    (hchain : A ∘ₗ persistentBoundary B C = 0) (b : OrthonormalBasis ι ℝ U) :
    (∑ i, ‖(persistentLaplacian A B C).ker.orthogonalProjectionOnto (b i)‖ ^ 2) /
        Fintype.card ι =
      (Module.finrank ℝ (PersistentHomology A B C) : ℝ) / Module.finrank ℝ U := by
  let K := (persistentLaplacian A B C).ker
  have hp : LinearMap.IsProj K K.starProjection.toLinearMap :=
    ⟨K.starProjection_apply_mem, fun _ hx => K.starProjection_eq_self_iff.mpr hx⟩
  have hsum :
      (∑ i, ‖K.orthogonalProjectionOnto (b i)‖ ^ 2) =
        LinearMap.trace ℝ U K.starProjection.toLinearMap := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    apply Finset.sum_congr rfl
    intro i _
    change ‖K.orthogonalProjectionOnto (b i)‖ ^ 2 = ⟪b i, K.starProjection (b i)⟫_ℝ
    rw [real_inner_comm (K.starProjection (b i)) (b i)]
    exact (K.re_inner_starProjection_eq_normSq (b i)).symm
  change (∑ i, ‖K.orthogonalProjectionOnto (b i)‖ ^ 2) / _ = _
  rw [hsum, hp.trace, ← Module.finrank_eq_card_basis b.toBasis]
  simp only [K, finrank_ker_persistent_laplacian A B C hchain]

end Qatlib.Papers.PersistBetti21.HodgeStructure.PersistentLaplacian
