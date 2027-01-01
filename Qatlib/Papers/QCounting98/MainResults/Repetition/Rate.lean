/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Repetition.Vote

@[expose] public section

/-!
# Failure bounds for the repeated physical measurements in Count and CountRel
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

/-- Probability of leaving the pilot loop at a given precision, conditional on reaching
that iteration. Every reading uses a fresh execution of Count. -/
def rate (V : Preparation P) (U : Preparation N) (F : Fin N → Bool) (r : ℕ) : ℝ :=
  chance (batch (sample V U F) r) (fires r)

/-- The two decisions at a stage partition the actual product distribution. -/
theorem stay_rate (V : Preparation P) (U : Preparation N) (F : Fin N → Bool) (r : ℕ) :
    chance (batch (sample V U F) r) (fun ω => ¬ fires r ω) = 1 - rate V U F r :=
  exclude _ _

/-- The stop probability belongs to the closed unit interval. -/
theorem rate_bounds (V : Preparation P) (U : Preparation N) (F : Fin N → Bool) (r : ℕ) :
    0 ≤ rate V U F r ∧ rate V U F r ≤ 1 := by
  refine ⟨positive_chance _ _, ?_⟩
  have h := positive_chance (batch (sample V U F) r) (fun ω => ¬ fires r ω)
  rw [stay_rate] at h
  linarith

/-- A very early stop has exponentially small probability in the number of pairs. -/
theorem early_rate (V : Preparation P) (U : Preparation N) (F : Fin N → Bool) (r : ℕ)
    (hP : 4 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N)
    (hx : (P : ℝ) * phase N (sourceMarked F).card ≤ 147 / 100) :
    rate V U F r ≤ (9999 / 10000 : ℝ) ^ r := by
  have hb : chance (sample V U F) (fun z => 1 < sourceFold P z) ≤ 99 / 200 := by
    have he := exclude (sample V U F) (fun z => 1 < sourceFold P z)
    simp only [not_lt] at he
    linarith [low V U F hP ht hx]
  have hm := majority (sample V U F) r (fun z => 1 < sourceFold P z) (fires r)
    (99 / 200) (by norm_num) hb (fun ω h => by convert! fire_majority r ω h using 4)
  norm_num at hm
  exact hm

/-- In the late tail, failure to stop has mass at most `(16/25)^r`. -/
theorem late_rate (V : Preparation P) (U : Preparation N) (F : Fin N → Bool) (r : ℕ)
    (hP : 4 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N)
    (hx : 2 ≤ (P : ℝ) * phase N (sourceMarked F).card) :
    1 - rate V U F r ≤ (16 / 25 : ℝ) ^ r := by
  have hb : chance (sample V U F) (fun z => ¬ 1 < sourceFold P z) ≤ 1 / 5 := by
    rw [exclude]
    linarith [high V U F hP ht hx]
  have hm := majority (sample V U F) r (fun z => ¬ 1 < sourceFold P z)
    (fun ω => ¬ fires r ω) (1 / 5) (by norm_num) hb
    (fun ω h => by convert! continue_majority (by omega : 2 ≤ P) r ω h using 4)
  rw [stay_rate] at hm
  norm_num at hm
  linarith only [hm]

end Qatlib.Papers.QCounting98.MainResults.Repetition
