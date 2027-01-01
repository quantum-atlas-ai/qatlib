/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Exact.Preliminary
public import Qatlib.Papers.QCounting98.MainResults.ActualCounting.ExactCountingProgram

@[expose] public section

/-!
# A matching expected lower bound for the positive-count three-call algorithm
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Exact

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.AmplitudeReadoutRefined
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped Classical

variable {N : ℕ}

/-- The exact query expectation pays the complete three-call bill on every terminal
grid, including severely underestimated rough labels. -/
theorem average_bill (hN : 0 < N) (F : Fin N → Bool) :
    actualExactExpectedQueries hN F = ∑ z : Pair N,
      pairWeight hN F z * ((2 * nextCor4RoughGrid N + observedFinalGrid z : ℕ) : ℝ) := by
  simp only [actualExactExpectedQueries, univ_product_univ, pairWeight,
    actualExactBranchQueries_eq]

/-- The lower bound holds for each positive marked count. It follows from the mass
of large observed grids and needs no claim about other problems. -/
theorem lower_cost (hN : 0 < N) (F : Fin N → Bool)
    (hp : 1 ≤ ((sourceMarked F).card : ℝ)) (ht : ((sourceMarked F).card : ℝ) ≤ N / 2) :
    15 * sqrt ((sourceMarked F).card * (N : ℝ)) ≤ actualExactExpectedQueries hN F := by
  rw [average_bill]
  let s := sqrt ((sourceMarked F).card * (N : ℝ))
  have h₀ : 0 ≤ s := Real.sqrt_nonneg _
  have h₁ := reliable_mass hN F
  calc
    _ ≤ ((31 / 32 : ℝ) ^ 2) * (16 * s) := by change 15 * s ≤ _; linarith
    _ ≤ (∑ z ∈ reliable N (sourceMarked F).card, pairWeight hN F z) * (16 * s) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ ∑ z ∈ reliable N (sourceMarked F).card,
        pairWeight hN F z * ((2 * nextCor4RoughGrid N + observedFinalGrid z : ℕ) : ℝ) := by
      rw [sum_mul]
      apply sum_le_sum
      intro z hz
      apply mul_le_mul_of_nonneg_left _ (pair_nonneg hN F z)
      rw [Nat.cast_add]
      exact (reliable_grid hN F hp ht hz).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => mul_nonneg (pair_nonneg hN F z) (Nat.cast_nonneg _))

/-- The three actual counting words attain the claimed success and expectation order. -/
theorem positive_counter (hN : 0 < N) (F : Fin N → Bool)
    (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    3/4 ≤ actualExactSuccessMass hN F ∧
    15 * sqrt ((sourceMarked F).card * (N : ℝ)) ≤ actualExactExpectedQueries hN F ∧
    actualExactExpectedQueries hN F ≤ (160*pi + 291) * sqrt ((sourceMarked F).card * (N : ℝ)) := by
  have hl : 1 ≤ ((sourceMarked F).card : ℝ) := by exact_mod_cast hp
  have hu : ((sourceMarked F).card : ℝ) ≤ (N : ℝ) / 2 := by
    linarith [show 2 * ((sourceMarked F).card : ℝ) ≤ N by exact_mod_cast ht]
  exact ⟨actual_exact_success hN F hl hu, lower_cost hN F hl hu,
    actual_exact_expected_queries_le hN F hl hu⟩

end Qatlib.Papers.QCounting98.MainResults.Exact
