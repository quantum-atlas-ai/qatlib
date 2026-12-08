module

import Qatlib.Papers.PauliBounds23.LearningBounds.NoisyBellEstimator
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.NonlinBool08.MainResults.BentCore
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Papers.PauliBounds23.LearningBounds

example (eigenvalues : BVec 2 → ℝ) (P : FinDist (BVec 2))
    (hP : ∀ a, P.prob a = noisyBellMass (1 / 2) (fun _ => 1) eigenvalues a) (b : BVec 2) :
    P.expect (correctedScore (1 / 2) 1 b) = eigenvalues b :=
  corrected_score_unbiased (1 / 2) (by norm_num) (fun _ => 1) eigenvalues P hP b

example (b a : BVec 2) : |correctedScore (1 / 2) 1 b a| = 4 := by
  rw [abs_corrected_score _ (by norm_num)]
  norm_num [attenuation]
