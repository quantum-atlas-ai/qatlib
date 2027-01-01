/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Strike.Advance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A concrete number of searches per address for any binary accuracy
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Strike

open Real (pi sqrt)
open scoped ENNReal
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Search
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

/-- For an n-bit address, a failed attempt after `3(n+d)` independent
rounds contributes at most `2^-d` even after charging all `2^n` searches. -/
theorem total_error (n d : ℕ) :
    ((2^n : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (3 / 4)) ^ (3*(n+d)) ≤
      ENNReal.ofReal ((1/2)^d) := by
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  calc
    _ ≤ 2 ^ n * ((1/2 : ℝ) ^ (n+d)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    _ = _ := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

/-- A numerical success bound obtained without a conditional transcript. -/
theorem confidence {p : ℝ≥0∞} {n d : ℕ}
    (h : 1 ≤ p + ((2^n : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (3 / 4)) ^ (3*(n+d))) :
    1 - ENNReal.ofReal ((1/2)^d) ≤ p := by
  exact tsub_le_iff_right.mpr (h.trans (add_le_add le_rfl (total_error n d)))

end Qatlib.Papers.QCounting98.MainResults.Strike
