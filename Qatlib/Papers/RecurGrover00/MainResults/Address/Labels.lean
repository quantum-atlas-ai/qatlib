/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Word.Physical
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

/-!
# Identification of the oracle and the acceptance event on an unchanged register
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Address

open Word
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Matrix

variable {X : Type} [DecidableEq X]

/-- Partition used to analyse the output for a particular oracle. -/
def layout (S : Finset X) : X ≃ StateIndex {i // i ∈ S} {i // i ∉ S} :=
  (Equiv.sumCompl (fun i => i ∈ S)).symm

/-- Phase query on the original address set. -/
def oracle (S : Finset X) (γ : ℝ) : Matrix X X ℂ :=
  Matrix.diagonal fun i => if i ∈ S then phase γ else 1

/-- The physical acceptance event becomes the left block in the analysis. -/
theorem event [Fintype X] (S : Finset X) :
    S.map (layout S).toEmbedding = generalizedMarkedEvent {i // i ∈ S} {i // i ∉ S} := by
  ext i
  cases i with
  | inl j =>
    apply iff_of_true
    · exact Finset.mem_map.mpr ⟨j.val, j.property, (layout S).apply_symm_apply (.inl j)⟩
    · simp [generalizedMarkedEvent]
  | inr j =>
    apply iff_of_false
    · intro h
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp h
      have h' : x = j.val := (layout S).injective (he.trans
        ((layout S).apply_symm_apply (.inr j)).symm)
      exact j.property (h' ▸ hx)
    · simp [generalizedMarkedEvent]

/-- Express the original diagonal query in the coordinates of §II. -/
theorem query [Fintype X] (S : Finset X) (γ : ℝ) :
    relabelGate (layout S) (oracle S γ) = generalizedPhaseQuery γ := by
  ext i j
  simp only [relabelGate,reindex_apply,submatrix_apply,oracle,generalizedPhaseQuery,
    diagonal_apply,(layout S).symm.injective.eq_iff]
  cases i with
  | inl k => simp [layout,k.property,phase]
  | inr k => simp [layout,k.property]

/-- The query is legal also for the empty and full sets. -/
theorem legal [Fintype X] (S : Finset X) (γ : ℝ) : oracle S γ ∈ unitaryGroup X ℂ := by
  rw [← relabelGate_mem_unitaryGroup (layout S),query]
  exact phase_query γ

end Qatlib.Papers.RecurGrover00.MainResults.Address
