/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite weighted moment matrices

The quadratic form of a Hankel matrix of moments is a sum of squared
polynomial evaluations. Positive weights at repeated nodes contribute to
the same evaluation. The matrix is positive definite through exactly the
number of distinct nodes with positive weight.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.SpectralForms.MomentGram

open Matrix Finset

variable {ι : Type*} [Fintype ι]

/-- Finite sequence of moments of a weighted real spectrum. -/
noncomputable def moment (x w : ι → ℝ) (k : ℕ) : ℝ := ∑ t, w t * x t ^ k

/-- Order-n Hankel matrix obtained from the weighted spectral moments. -/
noncomputable def hankel (x w : ι → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => moment x w (i.val + j.val)

/-- Polynomial evaluation at the rows of a finite spectrum. -/
noncomputable def evalMatrix (x : ι → ℝ) (n : ℕ) : Matrix ι (Fin n) ℝ :=
  Matrix.of fun t j => x t ^ j.val

/-- Distinct spectral nodes that have at least one strictly positive weight. -/
noncomputable def activeNodes (x w : ι → ℝ) : Finset ℝ := by
  classical
  exact (univ.filter (fun t => 0 < w t)).image x

private lemma mem_nodes {x w : ι → ℝ} {z : ℝ} :
    z ∈ activeNodes x w ↔ ∃ t, 0 < w t ∧ x t = z := by
  classical
  simp [activeNodes]

/-- The rectangular evaluation matrix factors every finite moment Hankel matrix. -/
theorem hankel_factor [DecidableEq ι] (x w : ι → ℝ) (n : ℕ) :
    hankel x w n = (evalMatrix x n)ᵀ * diagonal w * evalMatrix x n := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  simp only [hankel, Matrix.of_apply, moment, mul_diagonal, transpose_apply, evalMatrix, pow_add]
  apply sum_congr rfl
  intro k _
  ring

/-- Quadratic form as a weighted sum of squared sample values. -/
theorem hankel_form (x w : ι → ℝ) {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ (hankel x w n *ᵥ v) = ∑ t, w t * ((evalMatrix x n *ᵥ v) t) ^ 2 := by
  classical
  rw [hankel_factor, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  simp only [Matrix.vecMul_transpose, Matrix.mulVec_diagonal, dotProduct]
  apply sum_congr rfl
  intro k _
  ring

/-- Positive spectral weights, or zero give a positive semidefinite Hankel matrix. -/
theorem hankel_psd (x w : ι → ℝ) (hw : ∀ t, 0 ≤ w t) (n : ℕ) :
    (hankel x w n).PosSemidef := by
  classical
  rw [hankel_factor]
  simpa using (Matrix.PosSemidef.diagonal hw).conjTranspose_mul_mul_same (evalMatrix x n)

/-- A vector has zero moment energy exactly when its polynomial vanishes at all active nodes. -/
theorem hankel_null_iff (x w : ι → ℝ) (hw : ∀ t, 0 ≤ w t) {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ (hankel x w n *ᵥ v) = 0 ↔
      ∀ z ∈ activeNodes x w, (∑ j : Fin n, z ^ j.val * v j) = 0 := by
  classical
  rw [hankel_form, Finset.sum_eq_zero_iff_of_nonneg (fun t _ => mul_nonneg (hw t) (sq_nonneg _))]
  constructor
  · intro h z hz
    obtain ⟨t, ht, rfl⟩ := mem_nodes.mp hz
    have hs := h t (mem_univ t)
    have hv := (mul_eq_zero.mp hs).resolve_left ht.ne'
    simpa [evalMatrix, Matrix.mulVec, dotProduct] using hv
  · intro h t _
    by_cases ht : 0 < w t
    · have he := h (x t) (mem_nodes.mpr ⟨t, ht, rfl⟩)
      change w t * (∑ j : Fin n, (x t) ^ j.val * v j) ^ 2 = 0
      rw [he]; simp
    · rw [le_antisymm (le_of_not_gt ht) (hw t), zero_mul]

/-- Finite moment matrices are positive definite precisely up to the cardinality
of the active spectrum, with no restriction on repeated or zero-weight data. -/
theorem hankel_pd_iff (x w : ι → ℝ) (hw : ∀ t, 0 ≤ w t) (n : ℕ) :
    (hankel x w n).PosDef ↔ n ≤ (activeNodes x w).card := by
  classical
  let S := activeNodes x w
  let V : Matrix S (Fin n) ℝ := evalMatrix (fun z : S => z.val) n
  constructor
  · intro hpd
    have hinj : Function.Injective V.mulVecLin := by
      apply (LinearMap.ker_eq_bot).mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hzero
      by_contra hv
      have hz : v ⬝ᵥ (hankel x w n *ᵥ v) = 0 := (hankel_null_iff x w hw v).mpr (by
        intro z h
        exact congrFun hzero (⟨z, h⟩ : S))
      have hp := hpd.dotProduct_mulVec_pos hv
      simp [hz] at hp
    simpa [S] using V.mulVecLin.finrank_le_finrank_of_injective hinj
  · intro hcard
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hankel_psd x w hw n).1 ?_
    intro v hv
    have hnon := (hankel_psd x w hw n).dotProduct_mulVec_nonneg v
    simp only [star_trivial] at *
    apply lt_of_le_of_ne hnon
    intro heq
    have hvan := (hankel_null_iff x w hw v).mp heq.symm
    obtain ⟨f⟩ : Nonempty (Fin n ↪ S) := Function.Embedding.nonempty_iff_card_le.mpr (by simpa [S] using hcard)
    apply hv
    exact Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
      (Subtype.val_injective.comp f.injective) (fun j => hvan (f j).val (f j).property)

end Qatlib.Foundations.SpectralForms.MomentGram
