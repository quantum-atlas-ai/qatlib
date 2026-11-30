/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PersistBetti21.HodgeStructure.PersistentLaplacian
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Persistent Laplacian on a finite Euclidean chain segment

The larger boundary has two columns. The first couples the smaller and
complementary rows, and the second gives a nonzero surviving upper boundary.
The complementary Gram block is a rank-one projection on a two-dimensional
space. The lower boundary detects a third coordinate of the smaller space.
-/

open LinearMap
open scoped BigOperators InnerProductSpace
open Qatlib.Papers.PersistBetti21.HodgeStructure.PersistentLaplacian

noncomputable section

private abbrev W := EuclideanSpace ℝ (Fin 2)
private abbrev U := EuclideanSpace ℝ (Fin 3)

/-- The lower boundary takes the third coordinate. -/
private def lower : U →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 2

/-- The smaller rows of the upper boundary embed its two coordinates. -/
private def inside : W →ₗ[ℝ] U :=
  (toSpanSingleton ℝ U (EuclideanSpace.single 0 1)) ∘ₗ EuclideanSpace.projₗ 0 +
    (toSpanSingleton ℝ U (EuclideanSpace.single 1 1)) ∘ₗ EuclideanSpace.projₗ 1

/-- The first coordinate line in the complementary space. -/
private def outsideLine : Submodule ℝ W :=
  ℝ ∙ (EuclideanSpace.single 0 1 : W)

/-- The complementary rows give a rank-one projection with a nonzero kernel. -/
private def outside : W →ₗ[ℝ] W := outsideLine.starProjection.toLinearMap

/-- The lower boundary annihilates every smaller-row boundary. -/
private theorem chain_condition : lower ∘ₗ persistentBoundary inside outside = 0 := by
  ext y
  change lower (inside (y : W)) = 0
  simp [lower, inside, EuclideanSpace.projₗ]

/-- The complementary Gram block is its own Moore–Penrose inverse. -/
private theorem gram_inner_inverse :
    (outside ∘ₗ outside.adjoint) ∘ₗ outside ∘ₗ (outside ∘ₗ outside.adjoint) =
      outside ∘ₗ outside.adjoint := by
  have hs : outside.adjoint = outside := outsideLine.starProjection_isSymmetric.adjoint_eq
  have hp : outside ∘ₗ outside = outside := LinearMap.ext fun x =>
    outsideLine.starProjection_eq_self_iff.mpr (outsideLine.starProjection_apply_mem x)
  simp only [hs, hp]

/-- The complementary rows carry the first column, which also hits a smaller row. -/
example :
    outside (EuclideanSpace.single 0 1) ≠ 0 ∧ inside (EuclideanSpace.single 0 1) ≠ 0 := by
  constructor
  · change outsideLine.starProjection (EuclideanSpace.single 0 1) ≠ 0
    rw [outsideLine.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self _)]
    simp [EuclideanSpace.single]
  · intro h
    have h0 := congrArg (fun v : U => v 0) h
    simp [inside, EuclideanSpace.projₗ] at h0

/-- The second column lies in the restricted domain. -/
private def survivingChain : outside.ker := ⟨EuclideanSpace.single 1 1, by
  change outsideLine.starProjection (EuclideanSpace.single 1 1) = 0
  have ho : (EuclideanSpace.single 1 1 : W) ∈ outsideLineᗮ := by
    rw [outsideLine, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.single]
  change ((outsideLine.orthogonalProjectionOnto (EuclideanSpace.single 1 1)) : W) = 0
  simp [outsideLine.orthogonalProjectionOnto_eq_zero_iff.mpr ho]⟩

/-- The restricted upper boundary maps the surviving chain to a nonzero smaller chain. -/
example : persistentBoundary inside outside survivingChain ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : U => v 1) h
  simp [persistentBoundary, inside, survivingChain, EuclideanSpace.projₗ] at h1

example :
    0 < ⟪(EuclideanSpace.single 2 1 : U),
      persistentLaplacian lower inside outside (EuclideanSpace.single 2 1)⟫_ℝ := by
  rw [inner_persistent_laplacian]
  have h : lower (EuclideanSpace.single 2 1) = 1 := by simp [lower, EuclideanSpace.projₗ]
  rw [h, norm_one, one_pow]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one

example :
    (persistentLaplacian lower inside outside).ker =
      lower.ker ⊓ (persistentBoundary inside outside).rangeᗮ :=
  ker_persistent_laplacian lower inside outside

example :
    PersistentHomology lower inside outside ≃ₗ[ℝ]
      (persistentLaplacian lower inside outside).ker :=
  persistentHomologyEquivKernel lower inside outside chain_condition

example :
    Module.finrank ℝ (persistentLaplacian lower inside outside).ker =
      Module.finrank ℝ (PersistentHomology lower inside outside) :=
  finrank_ker_persistent_laplacian lower inside outside chain_condition

example :
    Module.finrank ℝ (persistentLaplacian lower inside outside).ker =
      Module.finrank ℝ ((inside.prod outside).range.mkQ ∘ₗ
        LinearMap.inl ℝ U W ∘ₗ lower.ker.subtype).range :=
  finrank_ker_eq_rank_cycle_image lower inside outside chain_condition

example :
    persistentBoundary inside outside ∘ₗ (persistentBoundary inside outside).adjoint =
      inside ∘ₗ inside.adjoint -
        (inside ∘ₗ outside.adjoint) ∘ₗ outside ∘ₗ (outside ∘ₗ inside.adjoint) :=
  persistent_up_eq_schur_complement inside outside outside gram_inner_inverse

example :
    (∑ i : Fin 3, ‖(persistentLaplacian lower inside outside).ker.orthogonalProjectionOnto
      (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ^ 2) / Fintype.card (Fin 3) =
      (Module.finrank ℝ (PersistentHomology lower inside outside) : ℝ) / Module.finrank ℝ U :=
  uniform_kernel_readout_eq_normalized_betti lower inside outside chain_condition
    (EuclideanSpace.basisFun (Fin 3) ℝ)

#print axioms inner_persistent_laplacian
#print axioms ker_persistent_laplacian
#print axioms persistentHomologyEquivKernel
#print axioms finrank_ker_persistent_laplacian
#print axioms finrank_ker_eq_rank_cycle_image
#print axioms persistent_up_eq_schur_complement
#print axioms uniform_kernel_readout_eq_normalized_betti
