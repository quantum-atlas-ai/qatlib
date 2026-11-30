/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.StateTesting26.MainResults.Moments.TracePairMoments
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.StateTesting26

private noncomputable def law : FinDist (Fin 2) where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

private def estimate (x : Fin 2) (_ : Unit) : ℝ :=
  if x = 0 then 1 else 3

example : pairExpectation law (pairScore estimate) = 4 := by
  rw [pair_score_mean]
  norm_num [FinDist.expect, Fin.sum_univ_two, law, estimate]

example : pairExpectation law (fun x y => pairScore estimate x y ^ 2) = 25 := by
  rw [pair_score_second_moment]
  norm_num [Fintype.sum_prod_type, FinDist.expect, Fin.sum_univ_two, law, estimate]
