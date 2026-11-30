/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LatticeSieve21.MainResults.BucketTail

/-! Strict consumers for a two-draw bucket of probability one half. -/

set_option warningAsError true

open Qatlib.Papers.LatticeSieve21.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped Classical

namespace QatlibTests.LatticeSieve21BucketTail

/-- A fair law on the two membership outcomes. -/
private noncomputable def fair : FinDist Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by rw [Fintype.sum_bool]; norm_num

/-- The positive Boolean outcome is a one-half-mass cap. -/
private theorem fair_cap_mass : eventMass fair (· = true) = 1 / 2 := by
  rw [eventMass, Finset.sum_filter, Fintype.sum_bool]
  norm_num [fair]

example : (independent (fun _ : Fin 2 => fair)).expect
    (fun ω => Real.exp (Real.log 2 * bucketCount (· = true) ω)) = 9 / 4 := by
  rw [bucket_exponential_moment, fair_cap_mass, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

example : eventMass (independent (fun _ : Fin 2 => fair))
      (fun ω => 2 ≤ bucketCount (· = true) ω) ≤ Real.exp (-(1 / 3)) := by
  have h := bucket_twice_mean_tail fair (· = true) 2
  rw [fair_cap_mass] at h
  norm_num at h ⊢
  exact h

end QatlibTests.LatticeSieve21BucketTail
