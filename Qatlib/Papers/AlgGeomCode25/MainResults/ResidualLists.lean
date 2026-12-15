/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Math.Combinatorics.FiniteCounts.SubsetIncidence.UniformPermutation
import Mathlib.Tactic

/-!
# Prange's expectation under uniform residual lists

[GuJordan2025], Eq. (9), concerns the satisfaction of the residual coordinates
after interpolation on an information set. Fix that information and its resulting
word before sampling the remaining lists. Independent permutations of given lists
implement the uniform fixed-cardinality ensemble. A common list size specializes
the coordinatewise expectation to the printed expression.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.AlgGeomCode25.MainResults

open Qatlib.Foundations.FiniteCounts.SubsetIncidence
open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- The realized number of satisfied constraints when the information-set positions
are satisfied and the remaining lists are inverse images under independent permutations. -/
def residualScore (known : Finset I) (word : I → A) (lists : I → Finset A) (ω : I → Equiv.Perm A) : ℝ :=
  ∑ i, if i ∈ known then 1 else if ω i (word i) ∈ lists i then 1 else 0

/-- Averaging over the product permutation space gives the individual residual
list densities without assuming they all have the maximum size. -/
theorem expected_residual_score (known : Finset I) (word : I → A) (lists : I → Finset A) :
    (∑ ω : I → Equiv.Perm A, residualScore known word lists ω) / Fintype.card (I → Equiv.Perm A) =
      ∑ i, if i ∈ known then 1 else (lists i).card / (Fintype.card A : ℝ) := by
  classical
  unfold residualScore
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ known
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have h := product_permutation_hit_fraction i (word i) (lists i)
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    convert h using 2
    simp

/-- For equal-sized residual lists, interpolation on k known coordinates gives
the expectation k+(n−k)r/|A| in this explicit random-list experiment. -/
theorem equal_list_expectation (known : Finset I) (word : I → A) (lists : I → Finset A) (r : ℕ)
    (hr : ∀ i ∉ known, (lists i).card = r) :
    (∑ ω : I → Equiv.Perm A, residualScore known word lists ω) / Fintype.card (I → Equiv.Perm A) =
      known.card + ((Fintype.card I : ℝ) - known.card) * (r / (Fintype.card A : ℝ)) := by
  classical
  rw [expected_residual_score]
  have he (i : I) : (if i ∈ known then (1 : ℝ) else (lists i).card / (Fintype.card A : ℝ)) =
      (if i ∈ known then 1 else 0) + (if i ∉ known then r / (Fintype.card A : ℝ) else 0) := by
    by_cases h : i ∈ known <;> simp [h, hr]
  simp_rw [he,Finset.sum_add_distrib]
  simp only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hc : (Finset.univ \ known).card = Fintype.card I - known.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  simp [Finset.filter_not,hc,Nat.cast_sub (Finset.card_le_univ known)]

end Qatlib.Papers.AlgGeomCode25.MainResults
