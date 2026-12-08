/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ExactSat15.MainResults.CountingOracle
import all Qatlib.Papers.ExactSat15.MainResults.CountingOracle
meta import QatlibTests.CrossPaper.ProofValue

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ExactSat15.MainResults.SearchComplexity
open Qatlib.Papers.ExactSat15.MainResults.XorReductionSubspace
open Qatlib.Papers.QCounting98.MainResults.ActualCounting

example {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    (hne : Nonempty (xorSolutionSet A b)) (legal : xorSolutionSet A b → Bool)
    (hpos : 1 ≤ (sourceMarked legal).card)
    (hhalf : 2 * (sourceMarked legal).card ≤ Fintype.card (xorSolutionSet A b)) :
    actualExactExpectedQueries (Fintype.card_pos_iff.mpr hne)
        (legal ∘ (Fintype.equivFin (xorSolutionSet A b)).symm) ≤
      (160 * Real.pi + 291) * countingQueryCost n (Matrix.rank A) (sourceMarked legal).card :=
  Qatlib.Papers.ExactSat15.MainResults.xor_candidate_counting_queries_le A b hne legal hpos hhalf

run_cmd do
  QatlibTests.CrossPaper.checkProofValue
    ``Qatlib.Papers.ExactSat15.MainResults.xor_candidate_counting_queries_le
    ``Qatlib.Papers.QCounting98.MainResults.ActualCounting.actual_exact_expected_queries_le
