/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite error accumulation

An affine recurrence bounds the propagated scalar error. Difference and weighted-sum estimates
apply the same pointwise tolerances to pairs of approximants and finite weighted data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Foundations.FiniteCertCore.ErrorBounds

/-- Propagate a single consistency budget through all explicit time steps. -/
theorem affine_recurrence_le (err : ℕ → ℝ) (q defect : ℝ) (hq : 0 ≤ q)
    (h : ∀ j, err (j + 1) ≤ q * err j + defect) (n : ℕ) :
    err n ≤ q ^ n * err 0 + defect * ∑ j ∈ Finset.range n, q ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      err (n + 1) ≤ q * err n + defect := h n
      _ ≤ q * (q ^ n * err 0 + defect * ∑ j ∈ Finset.range n, q ^ j) + defect := by
        gcongr
      _ = q ^ (n + 1) * err 0 + defect * ∑ j ∈ Finset.range (n + 1), q ^ j := by
        simp only [Finset.sum_range_succ', pow_succ', ← Finset.mul_sum]
        ring

/-- Two certified scalar approximations enclose the difference. -/
theorem difference_error_le (j jMask approx approxMask r rMask : ℝ)
    (h : |j - approx| ≤ r) (hm : |jMask - approxMask| ≤ rMask) :
    |(j - jMask) - (approx - approxMask)| ≤ r + rMask := by
  have he : (j - jMask) - (approx - approxMask) = (j - approx) - (jMask - approxMask) := by
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add h hm)

/-- Positive weights transfer a uniform local response error into an integrated error. -/
theorem weighted_interval {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) (r : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hxy : ∀ i ∈ s, |x i - y i| ≤ r) :
    |(∑ i ∈ s, w i * x i) - ∑ i ∈ s, w i * y i| ≤ r * ∑ i ∈ s, w i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (hw i hi), mul_comm r]
  exact mul_le_mul_of_nonneg_left (hxy i hi) (hw i hi)

end Qatlib.Foundations.FiniteCertCore.ErrorBounds
