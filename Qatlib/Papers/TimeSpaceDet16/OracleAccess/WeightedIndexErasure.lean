/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The uniform projection for weighted neighbor states

[TimeSpaceDet16], Appendix D, erases an index after loading an injective
neighbor list. Indexing the output space by the image of the list makes
the list a bijection. For the weighted start state, the uniform rank-one
projection on the index preserves the relative amplitudes, with success
probability equal to the reciprocal of the number of labels. This module
computes the projection and its Euclidean norm before amplitude
amplification or implementation of the walk reflections.

[Pinned preprint](https://arxiv.org/abs/1610.00581v1)
-/

namespace Qatlib.Papers.TimeSpaceDet16.OracleAccess.WeightedIndexErasure

open scoped BigOperators

noncomputable section

variable {I N : Type*} [Fintype I]

/-- Loading an injective list into a second register tags each weighted amplitude with
its neighbor. The neighbor type is the image of the list, including the extra label if used. -/
def taggedState [DecidableEq N] (f : I ≃ N) (a : EuclideanSpace ℂ I) :
    EuclideanSpace ℂ (I × N) :=
  WithLp.toLp 2 fun (i, v) => if f i = v then a i else 0

/-- The coefficient on each neighbor after contracting the index against the bra of the
unit vector `u`. Fixed-index projection has these coefficients in its unit index factor. -/
def contractIndex (u : EuclideanSpace ℂ I) (x : EuclideanSpace ℂ (I × N)) :
    EuclideanSpace ℂ N :=
  WithLp.toLp 2 fun v => ∑ i, star (u i) * x (i, v)

/-- The uniform index vector with amplitude the reciprocal square root of the list size. -/
def uniformIndex (I : Type*) [Fintype I] : EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun _ => ((√(Fintype.card I : ℝ))⁻¹ : ℝ)

/-- The uniform amplitude contributes reciprocal list size to the squared norm. -/
private theorem uniform_amplitude_norm_sq {D : ℝ} (hD : 0 ≤ D) :
    ‖(((√D)⁻¹ : ℝ) : ℂ)‖ ^ 2 = D⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg D)),
    inv_pow, Real.sq_sqrt hD]

/-- The uniform index vector has unit Euclidean norm when the label set is nonempty. -/
private theorem norm_uniform_index (I : Type*) [Fintype I] [Nonempty I] :
    ‖uniformIndex I‖ = 1 := by
  have hD : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hn : ‖uniformIndex I‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformIndex, PiLp.toLp_apply, uniform_amplitude_norm_sq hD.le,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hD)
  nlinarith [norm_nonneg (uniformIndex I)]

/-- Contracting a tagged state against the index bra multiplies each weight by the
conjugate index coefficient at that label. In particular a real weighted index
would multiply each real weight by itself. -/
theorem contract_tagged_state [DecidableEq N] (f : I ≃ N) (u a : EuclideanSpace ℂ I) (i : I) :
    contractIndex u (taggedState f a) (f i) = star (u i) * a i := by
  classical
  simp only [contractIndex, taggedState, PiLp.toLp_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- Projection of a normalized tagged state onto a uniform index preserves every neighbor
amplitude up to the same factor. The squared Euclidean norm of the retained coefficients
is the Born probability `1 / D`, since the index factor has unit norm. -/
theorem uniform_index_erasure [Fintype N] [DecidableEq N] [Nonempty I] (f : I ≃ N)
    (a : EuclideanSpace ℂ I) (ha : ‖a‖ = 1) :
    ‖uniformIndex I‖ = 1 ∧
      (∀ i, contractIndex (uniformIndex I) (taggedState f a) (f i) =
        (((√(Fintype.card I : ℝ))⁻¹ : ℝ) : ℂ) * a i) ∧
      ‖contractIndex (uniformIndex I) (taggedState f a)‖ ^ 2 = (Fintype.card I : ℝ)⁻¹ := by
  have hD : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hcoef (i : I) : contractIndex (uniformIndex I) (taggedState f a) (f i) =
      (((√(Fintype.card I : ℝ))⁻¹ : ℝ) : ℂ) * a i := by
    rw [contract_tagged_state]
    simp [uniformIndex, PiLp.toLp_apply]
  refine ⟨norm_uniform_index I, hcoef, ?_⟩
  rw [EuclideanSpace.norm_sq_eq, ← f.sum_comp]
  simp only [hcoef, norm_mul, mul_pow, uniform_amplitude_norm_sq hD.le]
  rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, ha]
  simp

end

end Qatlib.Papers.TimeSpaceDet16.OracleAccess.WeightedIndexErasure
