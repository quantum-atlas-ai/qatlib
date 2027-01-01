/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Strike.Mask

@[expose] public section

/-!
# The entire Grover search word with its additional address registers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Strike

open Matrix
open Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Search

variable {X : Type} [Fintype X] [DecidableEq X]
variable {F : X → Bool} {L : Finset X}

/-- Replace each phase poll with the original poll and one fixed,
input-independent membership gate controlled by the recorded addresses. -/
def extend (r : ℕ) : Circuit X → Circuit (X × Store X r)
  | [] => []
  | .gate U :: C => .gate (TensorGate U 1) :: extend r C
  | .query :: C => .query :: .gate (PhaseOracle present) :: extend r C

/-- The simulated Grover word has the same action on the live data. -/
theorem action (hL : L ⊆ sourceMarked F) (C : Circuit X) (ψ : QState X) :
    Run (PhaseOracle (fun p => F p.1)) (extend L.card C) (TensorState ψ (Ket (entries L))) =
      TensorState (Run (preparedMark (sourceMarked (remaining F L))) C ψ) (Ket (entries L)) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | gate U =>
      rw [extend, run_gate, run_gate, applyGate_tensorGate, applyGate_one]
      exact ih _
    | query =>
      rw [extend, run_query, run_gate, mask hL, run_query]
      exact ih _

/-- The number of original bit queries is unchanged. Gate counts refer
to unitary matrices, with a single membership matrix for the entire store. -/
theorem resources (r : ℕ) (C : Circuit X) (h : IsUnitaryCircuit C) :
    let W := LiftCircuit (extend r C)
    IsUnitaryCircuit W ∧ QueryCount W = QueryCount C ∧
      GateCount W = GateCount C + QueryCount C := by
  dsimp only
  rw [queryCount_liftCircuit, gateCount_liftCircuit]
  suffices hs : IsUnitaryCircuit (extend r C) ∧ QueryCount (extend r C) = QueryCount C ∧
      GateCount (extend r C) = GateCount C + QueryCount C from ⟨hs.1.lift, hs.2⟩
  induction C with
  | nil => simp [extend]
  | cons s C ih =>
    cases s with
    | gate U =>
      rw [isUnitaryCircuit_gate] at h
      obtain ⟨hu, hq, hg⟩ := ih h.2
      rw [extend, isUnitaryCircuit_gate]
      exact ⟨⟨tensorGate_unitary h.1 (by simp), hu⟩, by simp [hq], by simp [hg]; omega⟩
    | query =>
      rw [isUnitaryCircuit_query] at h
      obtain ⟨hu, hq, hg⟩ := ih h
      rw [extend, isUnitaryCircuit_query, isUnitaryCircuit_gate]
      exact ⟨⟨phaseOracle_unitary _, hu⟩, by simp [hq], by simp [hg]; omega⟩

end Qatlib.Papers.QCounting98.MainResults.Strike
