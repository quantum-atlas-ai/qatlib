/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Safe
public import Qatlib.Papers.QCounting98.MainResults.CountRel.History

@[expose] public section

/-!
# The printed relative error and success probability on the positive-count domain
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.CountRel

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N t c : ℕ}

/-- No event can carry more than all of the terminal mass at its stage. -/
theorem branch_bounds (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (E : ℝ → Prop) (i : ℕ) :
    0 ≤ branch V U F E i ∧ branch V U F E i ≤ stop U F i := by
  have hp := (stop_bounds U F i).1
  have hs : lastChance V U F E i ≤ 1 := by
    have h := positive_chance (sample (V i) U F) (fun z => ¬ E (result N z))
    rw [exclude] at h
    unfold lastChance
    linarith
  exact ⟨mul_nonneg hp (positive_chance _ _), mul_le_of_le_one_right hp hs⟩

/-- Every output predicate gives a convergent series of terminal masses. -/
theorem output_sum (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N)
    (E : ℝ → Prop) :
    HasSum (branch V U F E) (output V U F E) :=
  (Summable.of_nonneg_of_le (fun i => (branch_bounds V U F E i).1)
    (fun i => (branch_bounds V U F E i).2) (termination U F hp ht).summable).hasSum

/-- The total mass of printed values is one, with no discarded timeout branch. -/
theorem output_one (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    output V U F (fun _ => True) = 1 := by
  have h : branch V U F (fun _ => True) = stop U F := by
    funext i
    simp [branch, lastChance, chance, FinDist.sum_one]
  rw [output, h]
  exact (termination U F hp ht).tsum_eq

/-- The strict relative-error event is used for analysis only. -/
def closeCount (t c : ℕ) (x : ℝ) : Prop := |x - t| < (t : ℝ) / c

/-- Each eligible exit contributes at least 0.753 of its mass in successful last calls. -/
theorem success_branch (hc : 1 ≤ c) (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (ht : 2 * (sourceMarked F).card ≤ N) (i : ℕ) :
    753 / 1000 * safe U F i ≤ branch V U F (closeCount (sourceMarked F).card c) i := by
  unfold safe
  split
  · rename_i hx
    rw [branch, mul_comm]
    exact mul_le_mul_of_nonneg_left (final_call hc (V i) U F (grid_valid i) ht hx)
      (stop_bounds U F i).1
  rw [mul_zero]
  exact (branch_bounds V U F _ i).1

/-- Corollary 3 with the final precision exactly `cP`. The pilot budget depends only on
the database size. The proof is unconditional over all stopping histories. -/
theorem success (hc : 1 ≤ c) (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    3 / 4 ≤ output V U F (closeCount (sourceMarked F).card c) := by
  have h := hasSum_le (success_branch hc V U F ht)
    ((safe_summable U F hp ht).hasSum.mul_left (753 / 1000)) (output_sum V U F hp ht _)
  linarith only [h, safe_total U F hp ht]

end Qatlib.Papers.QCounting98.MainResults.CountRel
