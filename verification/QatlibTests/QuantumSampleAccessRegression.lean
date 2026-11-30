/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.LearningQuery.QuantumSampleAccess
import Mathlib.Tactic.NormNum

namespace QatlibTests.QuantumSampleAccessRegression

open Qatlib.Concepts.LearningQuery.QuantumSampleAccess
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Foundations.PureStateMath (BornProb)
open Qatlib.Foundations.PPTMatrix.OperatorCones (pureState)

private noncomputable def biased : FinDist (Fin 2) where
  prob x := if x = 0 then 2 / 3 else 1 / 3
  nonneg x := by split <;> norm_num
  sum_one := by rw [Fin.sum_univ_two]; norm_num

example : BornProb (quantumExample biased id) (0, 0) = 2 / 3 := by
  change BornProb (sampleState (classicalExamples biased id)) (0, 0) = 2 / 3
  rw [born_prob_sample]
  simp [classicalExamples, biased]

example : BornProb (quantumExample biased id) (0, 1) = 0 := by
  change BornProb (sampleState (classicalExamples biased id)) (0, 1) = 0
  rw [born_prob_sample]
  norm_num [classicalExamples]

example : BornProb (sampleRecord (classicalExamples biased id) 2) ![(0, 0), (1, 1)] = 2 / 9 := by
  rw [born_prob_record]
  norm_num [FinDist.probOf, Fin.prod_univ_two, classicalExamples, biased]

example : (uniformExamples (X := Fin 2) id).prob (1, 1) = 1 / 2 := by
  norm_num [uniformExamples, classicalExamples, uniform_input_prob]

example : computationalDephase (pureState (quantumExample biased id)) (0, 0) (1, 1) = 0 := by
  change computationalDephase (pureState (sampleState (classicalExamples biased id))) (0, 0) (1, 1) = 0
  rw [dephased_sample_eq]
  norm_num [Matrix.diagonal_apply]

example : classificationError biased id (fun _ => 0) = 1 / 3 := by
  norm_num [classificationError, Fin.sum_univ_two, biased]

end QatlibTests.QuantumSampleAccessRegression
