/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.TwoCopyEval25.MainResults.BellMagnitude

namespace QatlibTests.TwoCopyEval25Consumer

open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Papers.HHLManyBody22.HomOverlap
open Qatlib.Papers.TwoCopyEval25.MainResults

/-- An ordinary downstream module can consume the complete paired-readout target. -/
public theorem figure_one_magnitude : PairedMagnitude :=
  paired_magnitude

/-- Equal control and target bits carry the negative eigenvalue for a Y query. -/
theorem y_score_equal :
    pairedScore (fun _ : Fin 1 => Pauli1.Y) (fun _ : Fin 1 => (false, false)) = -1 := by
  simp [pairedScore, Qatlib.Papers.ExpLearnHuang21.bellPauliSign]

/-- Distinct control and target bits carry the positive eigenvalue for a Y query. -/
theorem y_score_different :
    pairedScore (fun _ : Fin 1 => Pauli1.Y) (fun _ : Fin 1 => (false, true)) = 1 := by
  simp [pairedScore, Qatlib.Papers.ExpLearnHuang21.bellPauliSign]

end QatlibTests.TwoCopyEval25Consumer
