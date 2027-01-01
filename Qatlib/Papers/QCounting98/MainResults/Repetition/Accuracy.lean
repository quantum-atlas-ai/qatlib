/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Repetition.Vote

@[expose] public section

/-!
# Exponential amplification of the original strict numerical windows
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Repetition

open Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open scoped Classical
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Frequency

variable {N P : ℕ}

open Real (pi sqrt)

/-- Numerical output of the repeated Count calls in the discussion after Corollary 2. -/
def medianCount (N r : ℕ) (ω : Fin (2 * r + 1) → Fin P) : ℝ :=
  sortedBlockMedian r (fun i => result N (ω i))

/-- The prescribed strict window remains strict after repetition. -/
theorem count_failure (V : Preparation P) (U : Preparation N) (F : Fin N → Bool) (r : ℕ)
    (ht : 2 * (sourceMarked F).card ≤ N) (hP : 4 ≤ P) :
    chance (batch (sample V U F) r) (fun ω =>
      ¬ |medianCount N r ω - (sourceMarked F).card| <
        2 * pi / P * sqrt ((sourceMarked F).card * (N : ℝ)) + pi ^ 2 / P ^ 2 * N) ≤
        (16 / 25 : ℝ) ^ r := by
  have hh := (theorem5 V U F (by omega) hP).2
  have h := strict_failure (sample V U F) r (result N) (sourceMarked F).card
    (2 * pi / P * sqrt ((sourceMarked F).card * (N : ℝ)) + pi ^ 2 / P ^ 2 * N)
    (1 / 5) (by norm_num) ((by norm_num : (1 : ℝ) - 1 / 5 ≤ 4 / 5).trans
      (four_fifths.trans hh))
  rw [show (4 : ℝ) * (1/5) * (1 - 1/5) = 16/25 by norm_num] at h
  exact h

/-- The same guarantee applies to the folded frequencies used by CountRel. -/
theorem frequency_failure (V : Preparation P) (U : Preparation N) (F : Fin N → Bool) (r : ℕ)
    (ht : 2 * (sourceMarked F).card ≤ N) (hP : 4 ≤ P) :
    chance (batch (sample V U F) r) (fun ω =>
      ¬ |reading r ω - (P : ℝ) * phase N (sourceMarked F).card| < 1) ≤ (16 / 25 : ℝ) ^ r := by
  have hh := unit_window V U F hP ht
  simp_rw [abs_sub_comm ((P : ℝ) * phase N (sourceMarked F).card)] at hh
  have h := strict_failure (sample V U F) r (fun z => (sourceFold P z : ℝ))
    ((P : ℝ) * phase N (sourceMarked F).card) 1 (1 / 5) (by norm_num)
    ((by norm_num : (1 : ℝ) - 1 / 5 ≤ 4 / 5).trans (four_fifths.trans hh))
  rw [show (4 : ℝ) * (1/5) * (1 - 1/5) = 16/25 by norm_num] at h
  exact h

/-- With `4n+3` readings the failure bound is strictly below `2⁻ⁿ` even for `n=0`. -/
theorem confidence (n : ℕ) :
    (16 / 25 : ℝ) ^ (2*n+1) < 1 / 2 ^ n := by
  rw [pow_succ, pow_mul, one_div, ← inv_pow]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (16/25)^2)
    (by norm_num : (16/25 : ℝ)^2 ≤ 2⁻¹) n
  exact lt_of_lt_of_le (mul_lt_of_lt_one_right (by positivity) (by norm_num)) h

/-- Exactly one complete Count word is executed for each sample, including the last. -/
theorem query_budget (V : Preparation P) (U : Preparation N) (r : ℕ) :
    (∑ _ : Fin (2*r+1), Qatlib.Foundations.QueryWordCore.Circuit.QueryCount
      (program V U)) = (2*r+1) * P := by
  rw [(program_spec V U (fun _ => false)).1]
  simp

end Qatlib.Papers.QCounting98.MainResults.Repetition
