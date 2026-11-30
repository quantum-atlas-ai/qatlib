/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumSearch05.MainResults.TargetQueryWord

/-!
# Fixed-point search from a one-qubit Hadamard state

A singleton target has initial success one half. At depth two the actual word
includes an inverse target call and has success `511/512`.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.FixedPointTargetQuery

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Papers.QuantumSearch05.MainResults
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Papers.QuantumSearch05.MainResults

/-- An ordinary consumer checks the exact query accounting and success for depth two. -/
theorem depth_two_target_queries_and_success :
    let s := ZeroStr 1
    let M : Finset (Reg 1) := {s}
    let w := fixedPointTargetWord s 2
    preparedDataQueries w = 4 ∧
    preparedInputQueries w = 9 ∧
    preparedFixedGates w = 4 ∧
    MeasureProb (ApplyGate (evaluatePrepared (sourcePhaseShift (Projector M)) (HadamardN 1) w)
      (Ket s)) M = 511 / 512 := by
  have h := fixed_point_target_word_counts (ZeroStr 1) 2
  have hq : queries 2 = 4 := by decide
  have hp := hadamard_fixed_point_marked_probability 1 {ZeroStr 1} 2
  dsimp only at hp
  rw [h.1, hq, Finset.card_singleton, card_reg] at hp
  refine ⟨h.1.trans hq, ?_, h.2.2.trans hq, ?_⟩
  · simpa [hq] using h.2.1
  · norm_num at hp
    exact hp

end QatlibTests.FixedPointTargetQuery
