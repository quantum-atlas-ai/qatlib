/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.KayeLafMos07.Amplification.ZeroSupport
import Qatlib.Papers.KayeLafMos07.PhaseEstimation.PowerCost
import Qatlib.Papers.NielsenChuang10.OrderFinding.UniformRetries
import Qatlib.Papers.RieffelPolak14.PrimitiveRoot.PrimeFactorTest

open Qatlib.Papers.RieffelPolak14 Qatlib.Papers.KayeLafMos07
open Qatlib.Concepts.PeriodSampling.OrderRecovery
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation.PoweredProgram

example : primitiveCheck 11 3 = false ∧ primitiveCheck 11 2 = true ∧
    primitiveCheck 2 1 = true := by decide +kernel

example : ((word 3).map repeatedCalls).sum = 7 := (repeated_word_cost 3).2

example : 1 - (2 : ℝ) ^ (-(1 - 1 : ℤ)) ≤ randomBaseSuccess 9 := by
  have hk : (9 : ℕ).primeFactors.card = 1 := by decide +kernel
  simpa only [hk, Nat.cast_one] using Qatlib.Papers.NielsenChuang10.corrected_base_bound 9 (by decide) (by decide)
