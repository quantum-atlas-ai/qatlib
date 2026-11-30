/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Unique solvability of the ridge-regularized training system

[RebentrostMohseniLloyd2014], Equation (5)
([arXiv v3](https://arxiv.org/pdf/1307.0471v3#page=2)), uses a saddle system with
a scalar bias, a zero-sum constraint on the coefficients, and a Gram matrix with
positive diagonal regularization. The saddle operator is bijective for a nonempty
training set. In particular, the rows of the training data need no rank assumption.

This establishes classical solvability of the displayed system. Eigenvalue cutoff,
quantum state preparation, and runtime require separate analysis.
-/

open scoped BigOperators Matrix

namespace Qatlib.Papers.QuantumSVM13.TrainSystem

/-- The block action of Equation (5), on the bias and coefficient vector.
The ridge parameter is the reciprocal of the paper's positive regularization parameter. -/
def ridgeSaddleMap {ι : Type} [Fintype ι] [DecidableEq ι]
    (kernel : Matrix ι ι ℝ) (ridge : ℝ) : (ℝ × (ι → ℝ)) →ₗ[ℝ] (ℝ × (ι → ℝ)) where
  toFun z := (∑ i, z.2 i, fun i => z.1 + ((kernel + ridge • 1) *ᵥ z.2) i)
  map_add' x y := by
    apply Prod.ext
    · exact Finset.sum_add_distrib
    · funext i
      simp [Matrix.mulVec_add, add_assoc, add_left_comm]
  map_smul' r x := by
    apply Prod.ext
    · simp [Finset.mul_sum]
    · funext i
      simp [Matrix.mulVec_smul, mul_add]

/-- A positive ridge shift makes the augmented saddle map bijective for every
positive semidefinite real kernel on a nonempty finite training set. -/
theorem ridge_saddle_bijective {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {kernel : Matrix ι ι ℝ} (hk : kernel.PosSemidef) {ridge : ℝ} (hr : 0 < ridge) :
    Function.Bijective (ridgeSaddleMap kernel ridge) := by
  let A := kernel + ridge • (1 : Matrix ι ι ℝ)
  have hA : A.PosDef := Matrix.PosDef.posSemidef_add hk (Matrix.PosDef.one.smul hr)
  let F := ridgeSaddleMap kernel ridge
  have hker (z : ℝ × (ι → ℝ)) (hz : F z = 0) : z = 0 := by
    have hs : ∑ i, z.2 i = 0 := congrArg Prod.fst hz
    have hi (i : ι) : z.1 + (A *ᵥ z.2) i = 0 := congrArg (fun p => p.2 i) hz
    have hvec : A *ᵥ z.2 = fun _ => -z.1 := funext fun i => by linarith [hi i]
    have hdot : z.2 ⬝ᵥ (A *ᵥ z.2) = 0 := by
      rw [hvec]
      simp only [dotProduct, ← Finset.sum_mul, hs, zero_mul]
    have hcoeff : z.2 = 0 := by
      by_contra hne
      have claim := hA.dotProduct_mulVec_pos hne
      rw [star_trivial, hdot] at claim
      exact (lt_irrefl 0) claim
    let i : ι := Classical.choice inferInstance
    have hbias : z.1 = 0 := by simpa [hcoeff] using hi i
    exact Prod.ext hbias hcoeff
  have hinj : Function.Injective F := by
    intro x y h
    have hzero : F (x - y) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hker _ hzero)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The actual Gram matrix of arbitrary real training features gives unique bias and
coefficient values for any label vector in Equation (5). -/
theorem exists_unique_ridge_training {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] (features : Matrix ι κ ℝ) (labels : ι → ℝ)
    {ridge : ℝ} (hr : 0 < ridge) :
    ∃! z : ℝ × (ι → ℝ), ridgeSaddleMap (features * featuresᴴ) ridge z = (0, labels) := by
  have h := ridge_saddle_bijective (Matrix.posSemidef_self_mul_conjTranspose features) hr
  obtain ⟨z, hz⟩ := h.2 (0, labels)
  exact ⟨z, hz, fun w hw => h.1 (hw.trans hz.symm)⟩

end Qatlib.Papers.QuantumSVM13.TrainSystem
