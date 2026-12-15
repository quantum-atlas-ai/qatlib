/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Prod
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.ForMathlib.RankFactorization
import Mathlib.Tactic.Ring

/-!
# Rank bounds for finite sums of local matrix transforms

The shared coefficient-matrix Schmidt rank is bounded by either coordinate
dimension, including the power-of-two bounds for qubit registers. Summing
left and right transforms increases rank by at most the number of terms.
The summands are given directly as matrices.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Concepts.TensorNetwork.RankTransforms

open Matrix Module

universe u v
variable {α : Type u} {β : Type v}

open Qatlib.Foundations.PPTMatrix.OperatorCones (coeffMatrix schmidtRank rank_add_le)

/-- The coefficient-matrix rank is bounded by either finite coordinate dimension. -/
theorem schmidtRank_le_min_card (v : α × β → ℂ) [Fintype α] [Fintype β] :
    schmidtRank v ≤ min (Fintype.card α) (Fintype.card β) :=
  le_min (Matrix.rank_le_card_height (coeffMatrix v))
    (Matrix.rank_le_card_width (coeffMatrix v))

/-- The coefficient-matrix rank for two qubit registers is at most two to the smaller register size. -/
theorem schmidtRank_le_two_pow_min {a b : ℕ}
    (v : (Fin a → Fin 2) × (Fin b → Fin 2) → ℂ) :
    schmidtRank v ≤ 2 ^ min a b := by
  have hα : Fintype.card (Fin a → Fin 2) = 2 ^ a := by simp [Fintype.card_pi]
  have hβ : Fintype.card (Fin b → Fin 2) = 2 ^ b := by simp [Fintype.card_pi]
  have h := schmidtRank_le_min_card v
  rw [hα, hβ] at h
  refine le_trans h ?_
  rcases Nat.le_total a b with hab | hab
  · rw [Nat.min_eq_left hab]
    exact Nat.min_le_left (2 ^ a) (2 ^ b)
  · rw [Nat.min_eq_right hab]
    exact Nat.min_le_right (2 ^ a) (2 ^ b)

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Left and right multiplication do not increase the middle matrix rank. -/
lemma rank_transform_le (X : Matrix m m ℂ) (M : Matrix m n ℂ) (Y : Matrix n n ℂ) :
    (X * M * Yᵀ).rank ≤ M.rank :=
  le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

/-- A finite sum of local matrix transforms increases rank by at most the number of terms. -/
theorem rank_sum_transform_finset_le {ι : Type*} (A : ι → Matrix m m ℂ)
    (B : ι → Matrix n n ℂ) (M : Matrix m n ℂ) (s : Finset ι) :
    (∑ k ∈ s, A k * M * (B k)ᵀ).rank ≤ s.card * M.rank := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    have h1 := rank_add_le (A k * M * (B k)ᵀ) (∑ j ∈ s, A j * M * (B j)ᵀ)
    have h2 := rank_transform_le (A k) M (B k)
    have h3 := (h1).trans (add_le_add h2 ih)
    rw [Finset.sum_insert hk, Finset.card_insert_of_notMem hk]
    exact h3.trans (le_of_eq (by ring))

/-- The sum over a finite index type increases rank by at most its cardinality. -/
theorem rank_sum_transform_le {ι : Type*} [Fintype ι] (A : ι → Matrix m m ℂ)
    (B : ι → Matrix n n ℂ) (M : Matrix m n ℂ) :
    (∑ k, A k * M * (B k)ᵀ).rank ≤ Fintype.card ι * M.rank := by
  have h := rank_sum_transform_finset_le A B M Finset.univ
  rwa [Finset.card_univ] at h

end Qatlib.Concepts.TensorNetwork.RankTransforms
