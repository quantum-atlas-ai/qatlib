/-
Copyright (c) 2026 David Turturean and Qatlib Contributors.
Adapted from the coordinate induction in the author's Average/Iterate.lean.
Released under the Apache License, Version 2.0 (see InfluenceBound/LICENSE and NOTICE).
Authors: David Turturean, Qatlib Contributors
-/
module

public import Qatlib.Papers.Influence26.InfluenceBound.Average.Iterate
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The explicit average over a coordinate subset

[Turturean2026], §8.1 and Lemma 8.2. The average here is the actual powerset sum in
the paper, so its row and influence guarantees apply to a specified function.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound.Average

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Uniformly flip a subset of the coordinates in R and average the resulting values. -/
noncomputable def subsetAverage (R : Finset ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  (∑ T ∈ R.powerset, f (flipSet x T)) / 2^R.card

omit [Fintype ι] in
/-- The empty set of coordinates leaves the function unchanged. -/
theorem subset_average_empty (f : Cube ι → ℝ) : subsetAverage ∅ f = f := by
  funext x
  simp [subsetAverage, flipSet_empty]

omit [Fintype ι] in
/-- Averaging over one new coordinate takes the arithmetic mean of the two old averages. -/
theorem subset_average_insert (R : Finset ι) {j : ι} (hj : j ∉ R) (f : Cube ι → ℝ) :
    subsetAverage (insert j R) f = avg j (subsetAverage R f) := by
  funext x
  have flip_insert (T : Finset ι) (hT : T ∈ R.powerset) :
      flipSet x (insert j T) = flipSet (flipSet x {j}) T := by
    have hjT : j ∉ T := fun h => hj ((mem_powerset.mp hT) h)
    funext i
    by_cases hi : i = j
    · subst i; simp [flipSet, hjT]
    · simp [flipSet, hi]
  unfold subsetAverage avg
  rw [sum_powerset_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
  rw [sum_congr rfl (fun T hT => congrArg f (flip_insert T hT))]
  field_simp

/-- Coordinate averaging over the finitely many subsets in the defining sum preserves the
row budget, loses at most the sum of the original influences in R, does not increase either
coordinate statistic, and annihilates each increment on R. -/
theorem subset_average_bounds (f : Cube ι → ℝ) (a : Cube ι → ι → ℝ) {K : ℝ}
    (ha : ∀ x i, 0 ≤ a x i) (hs : ∀ x, ∑ i, a x i ≤ K)
    (hr : ∀ x y, |f x - f y| ≤ ∑ i ∈ diffSet x y, a x i) (R : Finset ι) :
    ∃ b : Cube ι → ι → ℝ, (∀ x i, 0 ≤ b x i) ∧ (∀ x, ∑ i, b x i ≤ K) ∧
      (∀ x y, |subsetAverage R f x - subsetAverage R f y| ≤ ∑ i ∈ diffSet x y, b x i) ∧
      variance f ≤ variance (subsetAverage R f) + ∑ j ∈ R, inflR f j ∧
      (∀ k, inflR (subsetAverage R f) k ≤ inflR f k) ∧
      (∀ k, meanAbsIncr (subsetAverage R f) k ≤ meanAbsIncr f k) ∧
      (∀ j ∈ R, meanAbsIncr (subsetAverage R f) j = 0) := by
  induction R using Finset.induction_on with
  | empty =>
    rw [subset_average_empty]
    exact ⟨a, ha, hs, hr, by simp, fun _ => le_rfl, fun _ => le_rfl, by simp⟩
  | insert j R hj ih =>
    obtain ⟨b,hb,hK,hrow,hv,hI,hL,hz⟩ := ih
    rw [subset_average_insert R hj]
    obtain ⟨hn,hc,hcov⟩ := rows_avg j hb hK hrow
    refine ⟨_,hn,hc,hcov,?_,fun k => (inflR_avg_le j k _).trans (hI k),
      fun k => (meanAbsIncr_avg_le j k _).trans (hL k),?_⟩
    · rw [Finset.sum_insert hj]
      linarith [variance_avg j (subsetAverage R f), hI j]
    · intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact meanAbsIncr_avg_self _ _
      · exact le_antisymm ((meanAbsIncr_avg_le j i _).trans (hz i h).le) (Level.meanAbsIncr_nonneg _ _)

/-- The powerset average preserves the uniform mean. -/
theorem mean_subset_average (R : Finset ι) (f : Cube ι → ℝ) : mean (subsetAverage R f) = mean f := by
  induction R using Finset.induction_on with
  | empty => rw [subset_average_empty]
  | insert j R hj ih => rw [subset_average_insert R hj, mean_avg, ih]

end Qatlib.Papers.Influence26.InfluenceBound.Average
