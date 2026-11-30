/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Recommender18.MainResults.SourceDefinitions
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sampling a weighted sum of columns

[Tang2019], Proposition 4.3 and Algorithm 1, propose a row by sampling
from a mixture of weighted columns, then test it with a row-local acceptance
probability. The accepted distribution is the squared-coordinate law of the
weighted sum. For independent repetitions, the survival series gives the
expected trial count.

The matrix in this module stores the already-weighted entries `Vᵢⱼ wⱼ`.
The results concern the resulting probability law and trial count. Column
sampling access and query and time costs are separate.

[Fixed preprint](https://arxiv.org/html/1807.04271v3#S4.SS1)
-/

@[expose] public section

open scoped BigOperators
open Finset
open Qatlib.Papers.Recommender18.MainResults (l2Dist)

namespace Qatlib.Papers.Recommender18.MainResults

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The coordinate of the weighted linear combination at row `i`. -/
noncomputable def combinedRow (A : I → J → ℝ) (i : I) : ℝ :=
  ∑ j, A i j

/-- The squared weight of a row before combining its weighted entries. -/
noncomputable def rowEnergy (A : I → J → ℝ) (i : I) : ℝ :=
  ∑ j, (A i j) ^ 2

/-- The squared weight of a weighted column. -/
noncomputable def columnEnergy (A : I → J → ℝ) (j : J) : ℝ :=
  ∑ i, (A i j) ^ 2

/-- The total squared weight before combining the columns. -/
noncomputable def totalEnergy (A : I → J → ℝ) : ℝ :=
  ∑ i, rowEnergy A i

/-- The squared norm of the combined vector. -/
noncomputable def combinedEnergy (A : I → J → ℝ) : ℝ :=
  ∑ i, combinedRow A i ^ 2

/-- The row proposal mass, equal to its fraction of the total squared weight. -/
noncomputable def rowProposal (A : I → J → ℝ) (i : I) : ℝ :=
  rowEnergy A i / totalEnergy A

/-- The row-local acceptance probability of Proposition 4.3. A zero row has
proposal mass zero, and its acceptance is defined to be zero as well. -/
noncomputable def rowAcceptance (A : I → J → ℝ) (i : I) : ℝ :=
  combinedRow A i ^ 2 / ((Fintype.card J : ℝ) * rowEnergy A i)

/-- The unconditional mass of a row accepted on one proposal. -/
noncomputable def acceptedMass (A : I → J → ℝ) (i : I) : ℝ :=
  rowProposal A i * rowAcceptance A i

/-- The probability a single proposal is accepted. -/
noncomputable def successProbability (A : I → J → ℝ) : ℝ :=
  ∑ i, acceptedMass A i

omit [Fintype I] in
/-- The squared combined row is at most the column count times its row energy. -/
theorem combinedRow_sq_le (A : I → J → ℝ) (i : I) :
    combinedRow A i ^ 2 ≤ (Fintype.card J : ℝ) * rowEnergy A i := by
  simpa [combinedRow, rowEnergy, Finset.sum_const, nsmul_eq_mul] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1 : ℝ)) (A i)

/-- Summing the row bounds controls the squared norm of the combined vector. -/
theorem combinedEnergy_le (A : I → J → ℝ) :
    combinedEnergy A ≤ (Fintype.card J : ℝ) * totalEnergy A := by
  unfold combinedEnergy totalEnergy
  rw [mul_sum]
  exact sum_le_sum fun i _ => combinedRow_sq_le A i

/-- A positive row-local proposal law is obtained whenever the combined vector
is nonzero. -/
theorem rowProposal_isLaw (A : I → J → ℝ) (h : 0 < combinedEnergy A) :
    (∀ i, 0 ≤ rowProposal A i) ∧ ∑ i, rowProposal A i = 1 := by
  have hProduct := h.trans_le (combinedEnergy_le A)
  have hTotal : 0 < totalEnergy A := by
    by_contra! hNonpos
    exact (not_le_of_gt hProduct) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hNonpos)
  constructor
  · intro i
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hTotal.le
  · unfold rowProposal totalEnergy
    rw [← sum_div, div_self]
    exact hTotal.ne'

/-- Sampling a column by its energy and a row from that column by its squared
entries gives precisely the row proposal law. Zero energy columns contribute
zero to the mixture. -/
theorem rowProposal_eq_columnMixture (A : I → J → ℝ) (i : I) :
    rowProposal A i = ∑ j, (columnEnergy A j / totalEnergy A) *
      ((A i j) ^ 2 / columnEnergy A j) := by
  unfold rowProposal rowEnergy
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  by_cases hj : columnEnergy A j = 0
  · have hEntry : (A i j) ^ 2 ≤ columnEnergy A j := by
      change (A i j) ^ 2 ≤ ∑ row, (A row j) ^ 2
      exact single_le_sum (fun row _ => sq_nonneg (A row j)) (mem_univ i)
    have hZero : (A i j) ^ 2 = 0 := le_antisymm (hj ▸ hEntry) (sq_nonneg _)
    simp [hj, hZero]
  · by_cases ht : totalEnergy A = 0
    · simp [ht]
    · field_simp [hj, ht]

omit [Fintype I] in
/-- Each row has a valid acceptance probability, including zero rows. -/
theorem rowAcceptance_mem_Icc (A : I → J → ℝ) (i : I) :
    rowAcceptance A i ∈ Set.Icc (0 : ℝ) 1 := by
  have hDen : 0 ≤ (Fintype.card J : ℝ) * rowEnergy A i :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨div_nonneg (sq_nonneg _) hDen, ?_⟩
  unfold rowAcceptance
  rcases hDen.eq_or_lt with hZero | hPos
  · rw [← hZero, div_zero]
    norm_num
  · exact (div_le_one hPos).2 (combinedRow_sq_le A i)

/-- Before conditioning, the accepted mass is the squared combined coordinate
times a constant shared by every row. -/
theorem acceptedMass_eq (A : I → J → ℝ) (i : I) :
    acceptedMass A i = combinedRow A i ^ 2 / ((Fintype.card J : ℝ) * totalEnergy A) := by
  unfold acceptedMass rowAcceptance rowProposal
  by_cases hi : rowEnergy A i = 0
  · have hZero : combinedRow A i ^ 2 = 0 := le_antisymm
      (by simpa [hi] using combinedRow_sq_le A i) (sq_nonneg _)
    simp [hi, hZero]
  · by_cases hJ : (Fintype.card J : ℝ) = 0
    · simp [hJ]
    · by_cases ht : totalEnergy A = 0
      · simp [ht]
      · field_simp [hi, hJ, ht]

/-- The success probability is the reciprocal of the column count times the
cancellation factor of Proposition 4.3. -/
theorem successProbability_eq (A : I → J → ℝ) :
    successProbability A = combinedEnergy A / ((Fintype.card J : ℝ) * totalEnergy A) := by
  unfold successProbability combinedEnergy
  simp_rw [acceptedMass_eq, sum_div]

/-- A nonzero combined vector gives strictly positive success probability at
most one. -/
theorem successProbability_pos_le_one (A : I → J → ℝ) (h : 0 < combinedEnergy A) :
    0 < successProbability A ∧ successProbability A ≤ 1 := by
  have hDen := h.trans_le (combinedEnergy_le A)
  rw [successProbability_eq]
  exact ⟨div_pos h hDen, (div_le_one hDen).2 (combinedEnergy_le A)⟩

/-- Conditioning on a successful trial yields the exact squared-coordinate
law of the combined vector. -/
theorem conditional_acceptedLaw (A : I → J → ℝ) (h : 0 < combinedEnergy A) (i : I) :
    acceptedMass A i / successProbability A = combinedRow A i ^ 2 / combinedEnergy A := by
  have hDen := h.trans_le (combinedEnergy_le A)
  rw [acceptedMass_eq, successProbability_eq]
  field_simp [h.ne', hDen.ne']
  rw [mul_assoc, mul_div_cancel_right₀ _ hDen.ne']

/-- On a finite computational index the conditional law agrees with the
existing recommendation sampling distribution. -/
theorem conditional_acceptedLaw_eq_l2Dist {m : ℕ} (A : Fin m → J → ℝ)
    (h : (WithLp.toLp 2 (combinedRow A) : EuclideanSpace ℝ (Fin m)) ≠ 0) (i : Fin m) :
    acceptedMass A i / successProbability A = (l2Dist _ h).prob i := by
  have hNorm : 0 < ‖(WithLp.toLp 2 (combinedRow A) : EuclideanSpace ℝ (Fin m))‖ :=
    norm_pos_iff.mpr h
  have hEnergy : ‖(WithLp.toLp 2 (combinedRow A) : EuclideanSpace ℝ (Fin m))‖ ^ 2 =
      combinedEnergy A := EuclideanSpace.real_norm_sq_eq _
  rw [conditional_acceptedLaw A (hEnergy ▸ pow_pos hNorm 2) i]
  rw [Qatlib.Papers.Recommender18.MainResults.l2Dist_prob, hEnergy]

/-- With independent repeat-until-success trials, summing the masses of the
first accepted occurrence also gives the exact squared-coordinate law. -/
theorem repeated_acceptedLaw (A : I → J → ℝ) (h : 0 < combinedEnergy A) (i : I) :
    (∑' t : ℕ, (1 - successProbability A) ^ t * acceptedMass A i) =
      combinedRow A i ^ 2 / combinedEnergy A := by
  obtain ⟨hPos, hLe⟩ := successProbability_pos_le_one A h
  rw [tsum_mul_right, tsum_geometric_of_lt_one (sub_nonneg.mpr hLe) (by linarith),
    sub_sub_cancel, mul_comm, ← div_eq_mul_inv]
  exact conditional_acceptedLaw A h i

/-- The expected number of independent trials is the sum of survival
probabilities, equal to the column count times the cancellation factor. -/
theorem expected_trialCount (A : I → J → ℝ) (h : 0 < combinedEnergy A) :
    (∑' t : ℕ, (1 - successProbability A) ^ t) =
      (Fintype.card J : ℝ) * (totalEnergy A / combinedEnergy A) := by
  obtain ⟨hPos, hLe⟩ := successProbability_pos_le_one A h
  rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hLe) (by linarith),
    sub_sub_cancel, successProbability_eq, inv_div, mul_div_assoc]

end Qatlib.Papers.Recommender18.MainResults
