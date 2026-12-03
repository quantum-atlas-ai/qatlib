/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ManyBodyLearn21.GroundLearning.BornTraceConfidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The explicit source budget on the genuine maximally mixed qubit Born law. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.ManyBodyTraceConfidence

open Qatlib.Papers.ManyBodyLearn21.GroundLearning
open Qatlib.Concepts.ShadowModels.ShadowChannel
open scoped Classical

/-- With the explicit integer budget, genuine one-qubit data have simultaneous
trace-norm failure mass at most one half at tolerance one. -/
theorem mixed_qubit_trace_confidence :
    (tensorPauliLaw 1 mixedQubit mixed_qubit_density).probEvent
      (fun z : Fin 384 → Fin 1 → Fin 3 × Bool =>
        ∃ S : Finset (Fin 1), S.card ≤ 1 ∧ 1 ≤ siteSubsetTraceError 1 mixedQubit S z) ≤ 1/2 := by
  apply tensor_born_all_subsystems_trace_tail 1 1 384 (by decide) (by decide) (by decide)
    mixedQubit mixed_qubit_density 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The ordinary consumer resolves the exact fixed source target. -/
theorem consumes_simultaneous_pauli_confidence : simultaneousPauliConfidence :=
  simultaneous_pauli_confidence

end QatlibTests.ManyBodyTraceConfidence
