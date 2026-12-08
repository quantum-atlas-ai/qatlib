/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.PPTCompose26.Composition.QuantumAlgorithmBridge
import Mathlib.Tactic

/-!
# Trace normalization of a one-step entanglement-breaking channel

[TurtureanBao2026PPT], fixed draft of 20 October 2026, introduction,
lines 63–81. A trace replacement
is a channel exactly when its positive target has trace one. Its positive
entanglement-breaking index is already one. This distinguishes the
introductory equality from the heterogeneous composition bound in Theorem 1.
-/

@[expose] public section

namespace Qatlib.Papers.PPTCompose26

open scoped ComplexOrder
open Matrix Qatlib.Papers.PPTCompose26.Composition
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-- On a nonempty system, preserving trace on every input is equivalent
to normalizing the replacement matrix to trace one. -/
theorem replacement_trace_iff {d : ℕ} [NeZero d] (σ : Matrix (Fin d) (Fin d) ℂ) :
    TracePreserving (traceReplaceMap σ) ↔ σ.trace = 1 := by
  constructor
  · intro h
    have ht := h (Matrix.single (0 : Fin d) 0 (1 : ℂ))
    simpa only [traceReplaceMap_apply, trace_smul, trace_single_eq_same, one_smul] using ht
  · intro h A
    simp [traceReplaceMap_apply, trace_smul, h, smul_eq_mul]

/-- A normalized positive replacement target yields a trace-preserving
quantum channel whose underlying map is both PPT and one-step EB. -/
noncomputable def replacementChannel {d : ℕ} [NeZero d] (σ : Matrix (Fin d) (Fin d) ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) : QuantumChannel d d where
  map := traceReplaceMap σ
  completelyPositive := (isCompletelyPositive_iff_completelyPositive _).mp
    (isPPTMap_traceReplaceMap_of_posSemidef σ hσ).1
  tracePreserving := (replacement_trace_iff σ).mpr htr

/-- The normalized qubit channel discarding the input and preparing |0⟩
has index one, providing a counterexample even with trace preservation. -/
theorem normalized_qubit_index_one :
    ∃ C : QuantumChannel 2 2, IsPPTMap C.map ∧ ebIndex C.map = 1 ∧ ebIndex C.map ≠ 2 := by
  let σ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1,0]
  have hσ : σ.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> simp
  have ht : σ.trace = 1 := by simp [σ, trace_diagonal, Fin.sum_univ_two]
  obtain ⟨hP,hi⟩ := ebIndex_traceReplaceMap_of_posSemidef_eq_one σ hσ
  exact ⟨replacementChannel σ hσ ht, hP, hi, by change ebIndex (traceReplaceMap σ) ≠ 2; rw [hi]; decide⟩

end Qatlib.Papers.PPTCompose26
