/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QLearningGeom03.MainResults.AmplifiedLearningCircuit

/-!
# Consumer for perfect one-query learning

The membership oracle flips the answer bit on both inputs. The decoder identifies the
correct label with probability one after preparation, so the word requires no equivalence
calls. The consumer checks the probability of the actual circuit with the answer bit.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.AmplifiedLearningCircuit

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Papers.QLearningGeom03.MainResults

/-- The perfect preparation branch uses one membership query and retains unit success. -/
theorem perfect_preparation_with_one_membership_call :
    let w := amplifiedLearningWord (1 : Matrix Bool Bool ℂ) 1 false 0
    1 ≤ MeasureProb
      (ApplyGate (evaluatePrepared (TensorGate (preparedMark {false}) 1)
        (BitOracleOn (fun _ : Bool => true)) w) (TensorState (Ket false) Minus))
      ({false} ×ˢ (Finset.univ : Finset Bool)) ∧
    preparedInputQueries w = 1 ∧ preparedDataQueries w = 0 := by
  have hprob : MeasureProb
      (preparedAAState (impatientPreparation (1 : Matrix Bool Bool ℂ) 1 (fun _ => true)) false)
      {false} = (1 : ℝ) ^ 2 := by
    rw [impatientPreparation, one_mul, mul_one, preparedAAState, MeasureProb,
      Finset.sum_singleton, BornProb, applyGate_phaseOracle]
    simp [Ket]
  have h := amplified_learning_success_and_queries 1 1 (fun _ : Bool => true) false false
    (Matrix.unitaryGroup Bool ℂ).one_mem (Matrix.unitaryGroup Bool ℂ).one_mem
    1 (by norm_num) (by norm_num) hprob
  have hp := h.1
  have hm := h.2.1
  have he := h.2.2.1
  rw [amplification_rounds_of_perfect_preparation] at hp hm he
  exact ⟨by simpa using hp, by simpa using hm, he⟩

end QatlibTests.AmplifiedLearningCircuit
