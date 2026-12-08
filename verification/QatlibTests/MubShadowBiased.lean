/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MUBShadowWC23.PrintedInverse
public import Qatlib.Papers.MUBShadowWC23.SparseOverlap
public import Qatlib.Papers.MUBShadowWC23.TraceSquare

@[expose] public section

/-!
# The favored-basis sum and sparse Born probabilities

The qubit instance consumes the counterexample on the actual weighted
choice of Pauli measurements. The sparse and traceless statements use
the finite matrix and amplitude hypotheses in the fixed source.
-/

namespace QatlibTests.MubShadowBiased

open Qatlib.Papers.MUBShadowWC23
open scoped BigOperators

/-- A single favored-basis outcome does not reconstruct the actual mixed qubit. -/
theorem qubit_unit_bias :
    PrintedInverse.literalInverse PauliExample.qubitFrame 0 0 1
      (BiasedChannel.biasedChannel PauliExample.qubitFrame 0 1 PauliExample.maximallyMixed) ≠
        PauliExample.maximallyMixed :=
  PrintedInverse.printed_inverse_not_left

/-- At support one a crossing Born event has probability at most one half on a qubit. -/
theorem support_one_crossing (support : Finset (Fin 2)) (amplitude crossing : Fin 2 → ℂ)
    (normalized : ∑ j ∈ support, ‖amplitude j‖ ^ 2 = 1)
    (unbiased : ∀ j ∈ support, ‖crossing j‖ ^ 2 = 1 / (2 : ℝ))
    (hsize : support.card ≤ 1) :
    ‖∑ j ∈ support, amplitude j * crossing j‖ ^ 2 ≤ 1 / 2 := by
  simpa using SparseOverlap.sparse_born_bound support amplitude crossing normalized unbiased hsize

/-- A traceless qubit observable uses the trace of its square in the measured overlap sum. -/
theorem qubit_trace_squares (input : UniformChannel.Operator 2) (traceless : input.trace = 0)
    (coeff : Fin 3 → Fin 2 → ℂ)
    (hexpand : input = ∑ a, ∑ k, coeff a k • PauliExample.qubitFrame.atom a k) :
    (∑ a, ∑ k, (input * PauliExample.qubitFrame.atom a k).trace ^ 2) = (input * input).trace :=
  TraceSquare.trace_overlap_squares PauliExample.qubitFrame (by decide) input traceless coeff hexpand

end QatlibTests.MubShadowBiased
