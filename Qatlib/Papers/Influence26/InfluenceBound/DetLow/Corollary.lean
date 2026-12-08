/-
Copyright (c) 2026 David Turturean. Released under the Apache License, Version 2.0.
Adapted for the Qatlib module system and Mathlib 4.35. See LICENSE and NOTICE in InfluenceBound.
Authors: David Turturean, Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.DetLow.Main

/-!
# DetLow: two corollaries of `lowestBound`

Neither of them is used in the proof of `DetInequality`.

* `exists_lowest_le_bdry` — `LowestBound` is not vacuous: the determinant of the agreement
  matrix has a monomial of least total degree, and its exponent in each variable `j` is at
  most `bdry g j`.
* `exists_monomial_weight_le` — a weighted form: for nonnegative lengths `ℓ`, the determinant
  has a monomial of `ℓ`-weight at most `∑ j, ℓ j * bdry g j`.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound
namespace DetLow

open Finset MvPolynomial

/-- The agreement determinant has a lowest monomial with each exponent bounded by its coordinate boundary size. -/
theorem exists_lowest_le_bdry {ι : Type} [Fintype ι] [DecidableEq ι] (g : Cube ι → Bool) :
    ∃ m : ι →₀ ℕ, IsLowest (agMatrix g).det m ∧ ∀ j, m j ≤ bdry g j := by
  obtain ⟨hne, hb⟩ := lowestBound ι g
  obtain ⟨m, hm⟩ := exists_isLowest _ hne
  exact ⟨m, hm, hb m hm⟩

/-- A support monomial has weighted degree bounded by the weighted sum of boundary sizes. -/
theorem exists_monomial_weight_le {ι : Type} [Fintype ι] [DecidableEq ι] (g : Cube ι → Bool)
    (ℓ : ι → ℝ) (hℓ : ∀ j, 0 ≤ ℓ j) :
    ∃ m ∈ (agMatrix g).det.support,
      ∑ j, ℓ j * (m j : ℝ) ≤ ∑ j, ℓ j * (bdry g j : ℝ) := by
  obtain ⟨m, hm, hb⟩ := exists_lowest_le_bdry g
  refine ⟨m, hm.1, Finset.sum_le_sum fun j _ => ?_⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb j) (hℓ j)

end DetLow
end Qatlib.Papers.Influence26.InfluenceBound
