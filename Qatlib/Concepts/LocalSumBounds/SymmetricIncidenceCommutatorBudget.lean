/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-!
# Symmetric overlap bounds for nested commutators

Each nonvanishing nested commutator is charged to a pair of overlaps. Symmetry
permits both overlap terms to be summed by the same row of the weight matrix.
The resulting bound uses the square of the weighted row sum.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Concepts.LocalSumBounds

/-- The norm of a commutator is bounded by twice the product of the factor norms. -/
private theorem norm_local_bracket_le {A : Type*} [NormedRing A] (X Y : A) :
    ‖⁅X, Y⁆‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  rw [Ring.lie_def]
  calc
    _ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

/-- A nested commutator can be charged to one of two rooted overlap paths.
The sum of its norms is bounded by the square of the weighted overlap row,
summed with the norm of the root factor. A weight less than one certifies
that the corresponding pair commutes. -/
theorem norm_nested_sum_le_of_overlap_rows {A ι : Type*} [NormedRing A]
    (s : Finset ι) (B : ι → A) (q : ι → ι → ℝ)
    (hq : ∀ i j, 0 ≤ q i j)
    (hsym : ∀ i j, q i j = q j i)
    (hcomm : ∀ i j, q i j < 1 → Commute (B i) (B j)) :
    (∑ j ∈ s, ∑ i ∈ s, ∑ k ∈ s, ‖⁅B i, ⁅B j, B k⁆⁆‖) ≤
      8 * ∑ j ∈ s, ‖B j‖ * (∑ i ∈ s, q j i * ‖B i‖) ^ 2 := by
  let w (j i k : ι) := ‖B j‖ * (q j i * ‖B i‖) * (q j k * ‖B k‖)
  have hw (j i k : ι) : 0 ≤ w j i k :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (hq j i) (norm_nonneg _)))
      (mul_nonneg (hq j k) (norm_nonneg _))
  have hcharge (j i k : ι) (hi : 1 ≤ q j i) (hk : 1 ≤ q j k) :
      ‖B i‖ * ‖B j‖ * ‖B k‖ ≤ w j i k := by
    have hi' : ‖B i‖ ≤ q j i * ‖B i‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (norm_nonneg (B i))
    have hk' : ‖B k‖ ≤ q j k * ‖B k‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (norm_nonneg (B k))
    calc
      _ = ‖B j‖ * ‖B i‖ * ‖B k‖ := by rw [mul_comm ‖B i‖ ‖B j‖]
      _ ≤ w j i k := mul_le_mul (mul_le_mul_of_nonneg_left hi' (norm_nonneg _)) hk'
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (hq j i) (norm_nonneg _)))
  have hpoint (j i k : ι) : ‖⁅B i, ⁅B j, B k⁆⁆‖ ≤ 4 * (w j i k + w k i j) := by
    have hraw : ‖⁅B i, ⁅B j, B k⁆⁆‖ ≤ 4 * (‖B i‖ * ‖B j‖ * ‖B k‖) := by
      calc
        _ ≤ 2 * ‖B i‖ * ‖⁅B j, B k⁆‖ := norm_local_bracket_le _ _
        _ ≤ 2 * ‖B i‖ * (2 * ‖B j‖ * ‖B k‖) :=
          mul_le_mul_of_nonneg_left (norm_local_bracket_le _ _) (mul_nonneg (by norm_num) (norm_nonneg _))
        _ = _ := by ring
    by_cases hjk : 1 ≤ q j k
    · by_cases hji : 1 ≤ q j i
      · exact hraw.trans (mul_le_mul_of_nonneg_left
          ((hcharge j i k hji hjk).trans (le_add_of_nonneg_right (hw k i j))) (by norm_num))
      · by_cases hki : 1 ≤ q k i
        · have hkj : 1 ≤ q k j := by rwa [hsym k j]
          have hh' : ‖B i‖ * ‖B j‖ * ‖B k‖ ≤ w k i j := by
            calc
              _ = ‖B i‖ * ‖B k‖ * ‖B j‖ := by ring
              _ ≤ _ := hcharge k i j hki hkj
          exact hraw.trans (mul_le_mul_of_nonneg_left
            (hh'.trans (le_add_of_nonneg_left (hw j i k))) (by norm_num))
        · have hij := (hcomm j i (lt_of_not_ge hji)).symm
          have hik := (hcomm k i (lt_of_not_ge hki)).symm
          have hc := (hij.mul_right hik).sub_right (hik.mul_right hij)
          rw [Ring.lie_def, Ring.lie_def, hc.eq, sub_self, norm_zero]
          exact mul_nonneg (by norm_num) (add_nonneg (hw j i k) (hw k i j))
    · have he : ⁅B j, B k⁆ = 0 := by
        rw [Ring.lie_def, (hcomm j k (lt_of_not_ge hjk)).eq, sub_self]
      rw [he, Ring.lie_def, mul_zero, zero_mul, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (add_nonneg (hw j i k) (hw k i j))
  have hrotate :
      (∑ j ∈ s, ∑ i ∈ s, ∑ k ∈ s, w k i j) = ∑ j ∈ s, ∑ i ∈ s, ∑ k ∈ s, w j i k := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, w k i j := Finset.sum_comm
      _ = ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ s, w k i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, w k i j := Finset.sum_comm
      _ = _ := rfl
  have hcollapse (j : ι) :
      (∑ i ∈ s, ∑ k ∈ s, w j i k) = ‖B j‖ * (∑ i ∈ s, q j i * ‖B i‖) ^ 2 := by
    calc
      _ = ∑ i ∈ s, (‖B j‖ * (q j i * ‖B i‖)) * (∑ k ∈ s, q j k * ‖B k‖) := by
        simp only [w, Finset.mul_sum]
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
  calc
    _ ≤ ∑ j ∈ s, ∑ i ∈ s, ∑ k ∈ s, 4 * (w j i k + w k i j) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun k _ => hpoint j i k
    _ = 4 * ((∑ j ∈ s, ∑ i ∈ s, ∑ k ∈ s, w j i k) +
             (∑ j ∈ s, ∑ i ∈ s, ∑ k ∈ s, w k i j)) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ = _ := by
      rw [hrotate]
      simp_rw [hcollapse]
      ring

end Qatlib.Concepts.LocalSumBounds
