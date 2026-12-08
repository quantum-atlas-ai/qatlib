/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Threshold marking and the geometric measurement schedule

[KowadaEtAl2008], Eqs. (4)–(5) and Algorithm 2, distinguish the printed
oracle from the strict threshold update. The finite marked sets below
compare these two rules. Theorem 5, Eqs. (14)–(15), also uses a geometric
cost sum. We verify that sum exactly under its stated cost model. Actual
integer sampling, saturation, stopping times, and success probabilities
are outside this calculation.

* [Journal article](https://doi.org/10.1142/S021974990800361X)
-/

namespace Qatlib.Papers.MinSearch08

open scoped BigOperators

/-- Equation (4) includes the entire threshold fibre among the marked indices. -/
theorem weak_marks_eq_strict_union_ties {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder L] (f : ι → L) (threshold : L) :
    (Finset.univ.filter fun i => f i ≤ threshold) =
      (Finset.univ.filter fun i => f i < threshold) ∪
        (Finset.univ.filter fun i => f i = threshold) := by
  ext i
  simp [le_iff_lt_or_eq]

/-- The current threshold index is marked even if no strict improvement exists. -/
theorem marking_mismatch_at_incumbent {ι L : Type*} [LinearOrder L]
    (f : ι → L) (i : ι) :
    f i ≤ f i ∧ ¬ f i < f i := by
  exact ⟨le_rfl, lt_irrefl _⟩

/-- The sum from the first scheduled window through the last satisfies the
geometric identity in the proof of Theorem 5. The cleared form includes growth factor one. -/
theorem geometric_schedule_identity (growth : ℚ) (measurements : ℕ) :
    (growth - 1) * (∑ i ∈ Finset.range measurements, growth ^ (i + 1) / 2) =
      growth * (growth ^ measurements - 1) / 2 := by
  induction measurements with
  | zero => simp
  | succ measurements ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [pow_succ growth measurements]
      ring

end Qatlib.Papers.MinSearch08
