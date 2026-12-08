/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The overlap of repeated character samples

[RussellShparlinski2004], proof of Theorem 7, pp. 416–417, replaces
the quadratic character's zero values by signs before forming the
query states. We isolate the exceptional-root cost in Eq. (7) and
verify the tensor product factorization used in Eq. (8).
Character-sum estimates, polynomial root counts and the measurement
construction are inputs or subsequent steps.

* [Journal article](https://doi.org/10.1016/j.jco.2003.08.019)
-/

namespace Qatlib.Papers.CharRecon04

open scoped BigOperators

/-- The unit-sign completion of a real-valued quadratic character. -/
noncomputable def completeSign (χ : ℝ) : ℝ := if χ = 0 then 1 else χ

/-- Replacing zeros by one in the two query responses increases the absolute
product sum by at most the number of indices at which either character is zero. -/
theorem completed_overlap_le {A : Type*} [Fintype A]
    (f g : A → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1)
    [DecidablePred (fun x => f x = 0 ∨ g x = 0)] :
    |∑ x, completeSign (f x) * completeSign (g x)| ≤
      |∑ x, f x * g x| +
        ((Finset.univ.filter fun x => f x = 0 ∨ g x = 0).card : ℝ) := by
  classical
  let delta := fun x => completeSign (f x) * completeSign (g x) - f x * g x
  have hdecomp : (∑ x, completeSign (f x) * completeSign (g x)) =
      (∑ x, f x * g x) + ∑ x, delta x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by simp [delta])
  have hpoint : ∀ x, |delta x| ≤ if f x = 0 ∨ g x = 0 then (1 : ℝ) else 0 := by
    intro x
    by_cases hx : f x = 0 <;> by_cases hy : g x = 0 <;>
      simp [delta, completeSign, hx, hy, hf x, hg x]
  have hdelta : |∑ x, delta x| ≤
      ((Finset.univ.filter fun x => f x = 0 ∨ g x = 0).card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpoint x)
    simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using hsum
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add_right hdelta _)

/-- For independent query registers the absolute normalized overlap is the
single-register absolute overlap to the power of the number of registers. -/
theorem tensor_overlap_eq_power {A : Type*} [Fintype A] (w : A → ℝ) (k : ℕ) :
    |(∑ x : Fin k → A, ∏ i, w (x i)) / (Fintype.card A : ℝ) ^ k| =
      |(∑ x, w x) / (Fintype.card A : ℝ)| ^ k := by
  classical
  rw [← Fintype.prod_sum]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, ← abs_pow]

end Qatlib.Papers.CharRecon04
