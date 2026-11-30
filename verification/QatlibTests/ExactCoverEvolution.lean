/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AdiabaticNP01.MainResults.ExactCoverEvolution

set_option warningAsError true

open Qatlib.Papers.AdiabaticNP01.MainResults
open Qatlib.Papers.AdiabaticNP01.MainResults
open Qatlib.Foundations.PureStateMath

/-- The empty three-bit instance has no excess energy and its evolved state always
reads out a minimizer. -/
theorem exactCoverEvolutionEmpty (T : ℝ) :
    let I : ExactCoverInstance 3 := ⟨∅, by simp⟩
    1 ≤ MeasureProb (evolved I T T) (Finset.univ.filter I.IsMinViolation) := by
  let I : ExactCoverInstance 3 := ⟨∅, by simp⟩
  change 1 ≤ MeasureProb (evolved I T T) (Finset.univ.filter I.IsMinViolation)
  have hMin : I.minViolation = 0 := by decide +kernel
  have hCost (z : Bitstring 3) : I.violationCount z = 0 := by
    simp [I, ExactCoverInstance.violationCount]
  have hE : excessEnergy I (evolved I T T) ≤ 0 := by
    simp [excessEnergy, finalHamiltonian, hMin, hCost]
  simpa using minimum_readout I T 0 hE

/-- In a single three-variable clause, all three minus-basis bits contribute one
unit of driver energy. -/
theorem exactCoverDriverSingleClause :
    driverWeight (⟨{Finset.univ}, by simp⟩ : ExactCoverInstance 3) (fun _ => true) = 3 := by
  decide +kernel
