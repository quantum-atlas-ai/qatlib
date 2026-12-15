/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Measurement.ClusterPatterns.ClusterCompile.IsingClusterPulseCompilationStat

@[expose] public section

/-!
# Ising cluster pulse compilation

This module proves `IsingClusterPulseCompilation` by factoring the source pulse into its
controlled-Z and local frame components. The compiled word realizes the pulse on every input
state with a unitary circuit, zero oracle queries, and an exact gate count, in the
cluster-resource setting of [RaussendorfBriegel2000].

## Main statements

* `isingClusterPulseCompilation`: Establishes the pulse factorization, circuit semantics, and
  resource specification for ordered graph edges.

## References

* [Raussendorf and Briegel, 2000][RaussendorfBriegel2000]
-/

set_option backward.isDefEq.respectTransparency false

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath

set_option autoImplicit false
namespace Qatlib.Concepts.ClusterPatterns.ClusterCompile
open Qatlib

/-- Ordered graph edges possess an Ising pulse compilation with the specified matrix
factorization, unitary circuit, exact gate count, zero queries, and state semantics; see
[RaussendorfBriegel2000]. -/
theorem isingClusterPulseCompilation : IsingClusterPulseCompilation := by
  classical
  intro n edges _
  have hU : sourcePulse edges ∈ Matrix.unitaryGroup (Reg n) ℂ := by
    rw [sourcePulse_eq_frame_cz]
    exact (Matrix.unitaryGroup (Reg n) ℂ).mul_mem
      (frameMatrix_unitary edges) (czMatrix_unitary edges)
  refine ⟨sourcePulse_eq_frame_cz edges, hU, ?_, ?_, ?_, ?_⟩
  · apply (isUnitaryCircuit_append _ _).mpr
    exact ⟨unitary_gateList _ _ (fun e => networkCzGateB_unitary e.1 e.2),
      unitary_gateList _ _ localZ_unitary⟩
  · rw [compiledPulseWord, queryCount_append]
    simp only [czWord, frameWord, queryCount_gateList, Nat.add_zero]
  · rw [compiledPulseWord, gateCount_append]
    simp only [czWord, frameWord, gateCount_gateList, Finset.length_toList]
  · intro ψ
    rw [compiledPulseWord, run_append, run_czWord, run_frameWord,
      ← applyGate_mul, sourcePulse_eq_frame_cz]

end Qatlib.Concepts.ClusterPatterns.ClusterCompile
