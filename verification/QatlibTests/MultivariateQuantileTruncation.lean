/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MultivarMean21.MainResults.QuantileTruncation
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Quantile truncation consumer checks

The finite two-point law has values `(2, 1)` and `(0, 1)` with equal probability. The pilot
center is `(0, 1)`, so both the covariance trace and the centering error are positive.
At radius one, the omitted observation contributes a nonzero tail mean.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Qatlib.Papers.MultivarMean21.MainResults
open Qatlib.Papers.MultivarMean21.MainResults.QuantileTruncation
open scoped BigOperators

namespace QatlibTests.MultivariateQuantileTruncation

/-- An equiprobable law with one varying coordinate and one nonzero constant coordinate. -/
abbrev observations : FinRV 2 where
  Ω := Fin 2
  P := fun _ => 1 / 2
  P_nonneg := fun _ => by norm_num
  P_sum := by norm_num [Fin.sum_univ_two]
  X := fun ω i => if i = 0 then (if ω = 0 then 2 else 0) else 1

/-- The pilot center agrees with one observation. -/
def center : Vec 2 := fun i => if i = 0 then 0 else 1

/-- This distribution has covariance trace one. -/
theorem trace_eq_one : Matrix.trace observations.covMatrix = 1 := by
  norm_num [Matrix.trace, Matrix.diag_apply, observations, FinRV.covMatrix, FinRV.mean,
    Fin.sum_univ_two]

/-- The moment about the pilot is two by the covariance trace identity. -/
theorem moment_eq_two : momentAbout observations center = 2 := by
  rw [moment_about_eq_trace_add_sq, trace_eq_one]
  norm_num [observations, center, l2Err, l2Nat, FinRV.mean, Fin.sum_univ_two]

/-- The outer observation has probability one half, whether radius two is included at the
outer endpoint or radius one is excluded at the inner endpoint. -/
theorem outer_mass :
    eventMass observations (fun ω => 2 ≤ l2Err (observations.X ω) center) = 1 / 2 ∧
      eventMass observations (fun ω => 1 < l2Err (observations.X ω) center) = 1 / 2 := by
  constructor <;> simp only [eventMass, Finset.sum_filter, Fin.sum_univ_two] <;>
    norm_num [center, l2Err, l2Nat, Fin.sum_univ_two]

/-- The mass bound at the outer radius gives the sharp second-moment radius estimate. -/
theorem radius_bound : (2 : ℝ) ≤ Real.sqrt (2 / (1 / 2)) := by
  have h := radius_le_sqrt_moment_div_mass observations center 2 (1 / 2)
    (by norm_num) (by norm_num) (le_of_eq outer_mass.1.symm)
  rwa [moment_eq_two] at h

/-- The normalized outer shell contributes at most half a unit to the expected norm. -/
theorem normalized_shell_bound :
    (∑ ω ∈ Finset.univ.filter (fun ω =>
      1 < l2Err (observations.X ω) center ∧ l2Err (observations.X ω) center ≤ 2),
        observations.P ω * (l2Err (observations.X ω) center / 2)) ≤ 1 / 2 := by
  simpa [outer_mass.2] using normalized_shell_expected_norm_le observations center 1 2 (by norm_num)

/-- The omitted first coordinate is bounded by a unit of tail error. -/
theorem tail_bound : |tailMean observations center 1 0| ≤ 1 := by
  have h := abs_tail_mean_le observations center 1 0
  rw [moment_eq_two, outer_mass.2] at h
  norm_num at h
  exact h

/-- A biased estimate of the nonzero shell gives a recombined error of at most one quarter. -/
theorem recombination_bound : |center 0 + 3 / 4 - observations.mean 0| ≤ 1 / 4 := by
  let a : ℕ → ℝ := fun j => 2 * j
  let estimate : ℕ → Vec 2 := fun _ i => if i = 0 then 3 / 4 else 0
  have herror : ∀ j < 1, ∀ i : Fin 2,
      |estimate j i - shellMean observations center (a j) (a (j + 1)) i| ≤ 1 / 4 := by
    intro j hj i
    have hj0 : j = 0 := by omega
    subst j
    simp only [shellMean, tailMean, Finset.sum_filter, Fin.sum_univ_two]
    fin_cases i <;> norm_num [center, a, estimate, l2Err, l2Nat, Fin.sum_univ_two]
  have hmass : eventMass observations (fun ω => 2 < l2Err (observations.X ω) center) = 0 := by
    simp only [eventMass, Finset.sum_filter, Fin.sum_univ_two]
    norm_num [center, l2Err, l2Nat, Fin.sum_univ_two]
  have h := abs_recombined_mean_error_le observations center 1 a (by simp [a])
    estimate (fun _ => 1 / 4) herror 0
  norm_num [Finset.sum_range_succ, a, estimate, hmass] at h
  exact h

/-- An error of one in each of two coordinates gives a Euclidean bound of `√2`. -/
theorem euclidean_conversion : l2Err (fun _ : Fin 2 => 1) (fun _ => 0) ≤ Real.sqrt 2 := by
  simpa using euclidean_error_le_of_coordinate_error (fun _ : Fin 2 => 1) (fun _ => 0) 1
    (by norm_num) (fun _ => by norm_num)

#print axioms moment_about_eq_trace_add_sq
#print axioms radius_le_sqrt_moment_div_mass
#print axioms normalized_shell_expected_norm_le
#print axioms abs_tail_mean_le
#print axioms abs_recombined_mean_error_le
#print axioms euclidean_error_le_of_coordinate_error

end QatlibTests.MultivariateQuantileTruncation
