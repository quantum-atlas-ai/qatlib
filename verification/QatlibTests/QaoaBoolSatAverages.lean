/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QAOABoolSAT22.MainResults.ClausePoissonAverage
import Qatlib.Papers.QAOABoolSAT22.MainResults.PartitionGrowth

/-!
# Concrete consumers for random k-SAT path averages and partition growth

Two assignments agree on exactly one of their two variables. The first
position projects onto satisfaction and the second has a nontrivial phase.
The growth tests use two contributing weights and a nonzero Euclidean vector.
-/

namespace QatlibTests.QaoaBoolSatAverages

open Qatlib.Papers.QAOABoolSAT22.MainResults Qatlib.Papers.QAOABoolSAT22
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

private def paths (j : Fin 2) : Assignment 2 := fun i ↦ i == 0 && j == 1
private noncomputable def factors (j : Fin 2) : ℂ :=
  if j = 0 then -1 else Complex.I - 1

/-- Both assignments reject a signed literal only at their shared variable. -/
private theorem shared_rejection :
    literalRejection paths (Finset.univ : Finset (Fin 2)) = (1 / 4 : ℝ) := by
  classical
  have hcount : agreementCount paths (Finset.univ : Finset (Fin 2)) = 1 := by
    unfold agreementCount
    calc
      _ = ({1} : Finset (Fin 2)).card := by
        apply congrArg Finset.card
        ext i
        fin_cases i <;> simp [paths, Fin.forall_fin_two]
      _ = 1 := Finset.card_singleton _
  norm_num [literalRejection, hcount]

/-- A two-literal clause fails both paths with probability one sixteenth. -/
example :
    ((Finset.univ.filter fun σ : Clause 2 2 ↦ ∀ j : Fin 2, clauseSat σ (paths j) = false).card :
      ℝ) / 16 = 1 / 16 := by
  have h := uniform_clause_rejection (k := 2) (by decide) paths Finset.univ
  norm_num [shared_rejection] at h ⊢
  exact h

/-- The uniform average applies to the mixed projection and phase factors. -/
example :
    (∑ σ : Clause 2 2, clausePathWeight paths factors σ) / 16 =
      clausePathMoment 2 paths factors := by
  have h := uniform_clause_path_moment (k := 2) (by decide) paths factors
  norm_num at h ⊢
  exact h

/-- At density one, the Poisson law has mean two and uses actual two-literal clauses. -/
example :
    (∑' m : ℕ, (poissonWeight 1 2 m : ℂ) * ((4 : ℂ) ^ (2 * m))⁻¹ *
      ∑ σ : Fin m → Clause 2 2, ∏ i : Fin m, clausePathWeight paths factors (σ i)) =
      Complex.exp (2 * (clausePathMoment 2 paths factors - 1)) := by
  have h := poisson_clause_path_moment (k := 2) (by decide) 1 paths factors
  norm_num at h ⊢
  exact h

private noncomputable def coeff (a s : Fin 2) : ℂ := if a = s then 1 else 0
private noncomputable def point : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 2]
private noncomputable def weight (_ : Fin 2) : ℂ := 1 / 2

/-- The two equal weights sum to one. -/
private theorem sum_weight : ∑ s, weight s = 1 := by
  norm_num [weight, Fin.sum_univ_two]

/-- The diagonal coefficient matrix has unit row maxima. -/
private theorem coeff_le (a s : Fin 2) : ‖coeff a s‖ ≤ 1 := by
  unfold coeff
  split <;> simp

/-- The chosen vector gives the mean of two strictly positive real exponentials. -/
example : saddlePartition 1 coeff weight (fun _ ↦ -1) point ≠ 0 := by
  have hroot : qroot 1 (-1) = 1 := by simp [qroot]
  have hpos : 0 < Real.exp 1 / 2 + Real.exp 2 / 2 := by positivity
  have hsum :
      saddlePartition 1 coeff weight (fun _ ↦ -1) point =
        ((Real.exp 1 / 2 + Real.exp 2 / 2 : ℝ) : ℂ) := by
    norm_num [saddlePartition, Fin.sum_univ_two, coeff, hroot, point, weight, Complex.ofReal_exp]
    ring
  rw [hsum]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- The power bound applies at a nonzero point with sample size three. -/
example :
    ‖saddlePartition 1 coeff weight (fun _ ↦ -1) point ^ 3‖ ≤
      (∑ s, ‖weight s‖) ^ 3 *
      Real.exp (3 * ∑ a : Fin 2, 1 * ‖(-1 : ℂ)‖ ^ ((2 : ℝ)⁻¹) * ‖point a‖) := by
  simpa using norm_partition_pow_le 1 coeff weight (fun _ ↦ -1) (fun _ ↦ 1) coeff_le 3 point

/-- The logarithmic bound applies to the same nonzero partition. -/
example :
    ‖Complex.exp (3 * Ffun 1 coeff weight (fun _ ↦ -1) point)‖ ≤
      (∑ s, ‖weight s‖) ^ 3 *
      Real.exp (3 * ∑ a : Fin 2, 1 * ‖(-1 : ℂ)‖ ^ ((2 : ℝ)⁻¹) * ‖point a‖) := by
  simpa using
    norm_exp_saddle_le 1 coeff weight sum_weight (fun _ ↦ -1) (fun _ ↦ 1) coeff_le 3 point

/-- The Euclidean bound supplies a single constant for all sample sizes. -/
example :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖Complex.exp (n * Ffun 1 coeff weight (fun _ ↦ -1) point)‖ ≤
        (∑ s, ‖weight s‖) ^ n * Real.exp (n * C * ‖point‖) := by
  obtain ⟨C, hC, h⟩ :=
    exists_uniform_euclidean_saddle_bound 1 coeff weight sum_weight (fun _ ↦ -1)
  exact ⟨C, hC, fun n ↦ h n point⟩

#print axioms uniform_clause_rejection
#print axioms uniform_clause_path_moment
#print axioms poisson_clause_path_moment
#print axioms norm_partition_pow_le
#print axioms norm_exp_saddle_le
#print axioms exists_uniform_euclidean_saddle_bound

end QatlibTests.QaoaBoolSatAverages
