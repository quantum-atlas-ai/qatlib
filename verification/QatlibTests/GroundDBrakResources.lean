/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.CzAccounting

@[expose] public section

/-!
# Consumers for the physical CZ resource ledger

These consumers separately elaborate the arbitrary-angle source matrix, the
warm-start circuit-size convention, and the evaluation counts.
-/

namespace QatlibTests.GroundDBrakResources

open Qatlib.Papers.GroundDBrak24.MainResults
open CzAccounting

/-- A physically compiled RBS acts as the source matrix on both excitation sectors. -/
theorem rbs_matrix (θ : ℝ) :
    (RbsCompilation.stages.reverse.map (RbsCompilation.stageMatrix θ)).prod =
      RbsCompilation.beamSplitter θ :=
  RbsCompilation.stages_implement_beam_splitter θ

/-- Three layers on ten wires contribute twelve CZs per qubit in the source metric. -/
theorem warm_circuit_size (angles : ℕ → Fin 2 → ℝ) :
    czCount (compiledWarm 10 (warmRbsWord 10 3) angles) / 10 = 12 :=
  ten_wire_cz_per_qubit 3 angles

/-- The short warm-start calculation uses the actual gate word, independently of angles. -/
theorem warm_training_cost (angles : ℕ → ℝ) (offset : ℝ) :
    vqeCost 10 500 (warmRbsWord 10 3) angles offset = 14400000 :=
  (table_warm_costs angles offset).1

/-- Two fixed-layout evaluations contribute two counts to the refinement ledger. -/
theorem two_refinement_evaluations (training n : ℕ) (first second : List NativeGate)
    (hfirst : czCount first = n) (hsecond : czCount second = n) :
    refinementCost training [first, second] = training + 2 * n := by
  apply refinement_cost_eq
  simp [hfirst, hsecond]

end QatlibTests.GroundDBrakResources
