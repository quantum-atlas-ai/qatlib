/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Centering the first-order term of a normalized density entry

The normalized product has an exact second-order remainder. In a
conditional cell, averaging annihilates the linear part and pays only the
weighted remainder.
-/

namespace Qatlib.Concepts.FiniteProb.GaussianBounds

/-- An entry of the normalized outer product admits an exact remainder
after removal of its affine response at the reference vector. -/
public theorem normalized_product_remainder
    (a b u v n k s : ℝ) (hn : n ≠ 0) (hN : n + 2 * k + s ≠ 0) :
    (a + u) * (b + v) / (n + 2 * k + s) - a * b / n -
        (a * v + u * b - 2 * k * (a * b / n)) / n =
      (u * v - s * (a * b / n) - (2 * k + s) *
        ((a + u) * (b + v) / (n + 2 * k + s) - a * b / n)) / n := by
  field_simp [hn, hN]; ring

/-- Nonnegative weights turn a centered affine error with a uniformly
bounded remainder into a bound on the averaged error. -/
public theorem abs_weighted_centered_remainder
    {ι : Type*} [Fintype ι] (w f linear remainder energy : ι → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hsplit : ∀ i, f i = linear i + remainder i)
    (hcenter : ∑ i, w i * linear i = 0)
    (hrem : ∀ i, |remainder i| ≤ C * energy i) :
    |∑ i, w i * f i| ≤ C * ∑ i, w i * energy i := by
  have hbalance : ∑ i, w i * f i = ∑ i, w i * remainder i := by
    calc
      _ = ∑ i, (w i * linear i + w i * remainder i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hsplit i, mul_add]
      _ = _ := by rw [Finset.sum_add_distrib, hcenter, zero_add]
  rw [hbalance]
  calc
    _ ≤ ∑ i, |w i * remainder i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |remainder i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]
    _ ≤ ∑ i, w i * (C * energy i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrem i) (hw i)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end Qatlib.Concepts.FiniteProb.GaussianBounds
