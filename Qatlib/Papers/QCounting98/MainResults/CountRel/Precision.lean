/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Repetition.Rate
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Explicit dyadic pilot grids and a logarithmic repetition budget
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

/-- Step 2(a) doubles the initial two before any measurement is taken. -/
def grid (i : ℕ) : ℕ := 2 ^ (i + 2)

/-- The source loop always starts at four. -/
theorem grid_initial : grid 0 = 4 := rfl

/-- The clock precision doubles after every unsuccessful pilot. -/
theorem grid_next (i : ℕ) : grid (i+1) = 2 * grid i := by
  rw [grid, grid, show i + 1 + 2 = i + 2 + 1 by omega, pow_succ']

/-- Later clock sizes as multiples of the clock at a fixed stage. -/
theorem grid_add (j d : ℕ) : grid (j+d) = 2 ^ d * grid j := by
  rw [grid, grid, show j+d+2 = d+(j+2) by omega, pow_add]

/-- All pilots are on legal source grids. -/
theorem grid_valid (i : ℕ) : 4 ≤ grid i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [grid_next]; omega

/-- For each new stage the clock size grows strictly. -/
theorem grid_mono : StrictMono grid := by
  refine strictMono_nat_of_lt_succ (fun i => ?_)
  rw [grid_next]
  have := grid_valid i
  omega

/-- Number of pairs before the single tie-breaking reading. All stages use the same
value. This depends on the known database size alone. -/
def pairs (N : ℕ) : ℕ := 10000 * (Nat.log 2 (Nat.log 2 N) + 12)

/-- The actual odd sample count is within fixed constants of one plus the binary
iterated logarithm. -/
theorem batch_size (N : ℕ) :
    1 + Nat.log 2 (Nat.log 2 N) ≤ 2 * pairs N + 1 ∧
      2 * pairs N + 1 ≤ 240001 * (1 + Nat.log 2 (Nat.log 2 N)) := by
  unfold pairs
  omega

/-- The late continuation probability is at most one quarter, strictly smaller than
the reciprocal grid growth factor. -/
theorem late_decay (N : ℕ) : (16 / 25 : ℝ) ^ pairs N ≤ 1 / 4 := by
  have h : 4 ≤ pairs N := by unfold pairs; omega
  exact le_trans (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 16 / 25) (by norm_num) h)
    (by norm_num)

end Qatlib.Papers.QCounting98.MainResults.CountRel
