/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Tail

@[expose] public section

/-!
# Summing premature stops against the normalized first-exit law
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

/-- Weight of a stop outside the low-frequency regime. Used only in the proof. -/
def safe (U : Preparation N) (F : Fin N → Bool) (i : ℕ) : ℝ :=
  if 147 / 100 ≤ (grid i : ℝ) * phase N (sourceMarked F).card then stop U F i else 0

/-- The safe part of the stop law is a nonnegative subdistribution. -/
theorem safe_bounds (U : Preparation N) (F : Fin N → Bool) (i : ℕ) :
    0 ≤ safe U F i ∧ safe U F i ≤ stop U F i := by
  have h := (stop_bounds U F i).1
  unfold safe
  split <;> exact ⟨by linarith, by linarith⟩

/-- The entire safe subdistribution can be summed over the infinitely many clocks. -/
theorem safe_summable (U : Preparation N) (F : Fin N → Bool)
    (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    Summable (safe U F) :=
  Summable.of_nonneg_of_le (fun i => (safe_bounds U F i).1)
    (fun i => (safe_bounds U F i).2) (termination U F hp ht).summable

/-- Unconditional mass of all premature stops at one precision. -/
theorem premature (U : Preparation N) (F : Fin N → Bool)
    (ht : 2 * (sourceMarked F).card ≤ N) (i : ℕ) :
    stop U F i - safe U F i ≤ risk N := by
  unfold safe
  split
  · rw [sub_self]; exact risk_nonneg _
  rename_i h
  rw [sub_zero]
  exact (stop_bounds U F i).2.2.trans (early_rate (walsh (i+2)) U F (pairs N)
    (grid_valid i) ht (le_of_not_ge h))

/-- A lower bound on the unconditional probability of stopping at a precision suitable
for the last call. It includes every history with any number of bad pilot records. -/
theorem safe_total (U : Preparation N) (F : Fin N → Bool)
    (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    499 / 500 ≤ ∑' i, safe U F i := by
  obtain ⟨j, hj, _, hh⟩ := transition hp ht
  have hd : (∑' i, (stop U F i - safe U F i)) =
      ∑ i ∈ range j, (stop U F i - safe U F i) := by
    apply tsum_eq_sum
    intro i hi
    have h := hh i (by simpa using hi)
    rw [safe, ite_eq_left (by linarith), sub_self]
  have hn : 2 ≤ N := by omega
  have h₁ := sum_le_sum (s := range j) (fun i _ => premature U F ht i)
  rw [sum_const, card_range, nsmul_eq_mul, ← hd] at h₁
  have ht' := termination U F hp ht
  rw [ht'.summable.tsum_sub (safe_summable U F hp ht), ht'.tsum_eq] at h₁
  have hj' : (j : ℝ) ≤ (Nat.log 2 N : ℝ) + 2 := by exact_mod_cast hj
  linarith only [h₁, total_risk hn, mul_le_mul_of_nonneg_right hj' (risk_nonneg N)]

end Qatlib.Papers.QCounting98.MainResults.CountRel
