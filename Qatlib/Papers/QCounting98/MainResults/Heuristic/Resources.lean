/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Heuristic.Compile

@[expose] public section

/-!
# Reversible heuristic use in the measured search attempts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Heuristic

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt

variable {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

omit [Fintype X] [Fintype R] in
/-- Each query gives one pair of heuristic access gates, in addition to the
original input-independent gates. The original query count is preserved. -/
theorem counts (F : X → Bool) (G : (X → Bool) → R → X) (x₀ : X) (C : Circuit R) :
    let W := LiftCircuit (expand F G x₀ C)
    QueryCount W = QueryCount C ∧
      GateCount W = GateCount C + 2 * QueryCount C := by
  dsimp only
  rw [queryCount_liftCircuit, gateCount_liftCircuit]
  induction C with
  | nil => simp [expand]
  | cons s C ih =>
    cases s <;> simp [expand, ih.1, ih.2] <;> omega

/-- Unitarity requires no injectivity hypothesis on the heuristic. -/
theorem legal (F : X → Bool) (G : (X → Bool) → R → X) (x₀ : X)
    (C : Circuit R) (h : IsUnitaryCircuit C) :
    IsUnitaryCircuit (LiftCircuit (expand F G x₀ C)) := by
  apply IsUnitaryCircuit.lift
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons s C ih =>
    cases s with
    | gate U =>
      rw [expand, isUnitaryCircuit_gate]
      rw [isUnitaryCircuit_gate] at h
      exact ⟨tensorGate_unitary h.1 (by simp), ih h.2⟩
    | query =>
      rw [expand, isUnitaryCircuit_gate, isUnitaryCircuit_query, isUnitaryCircuit_gate]
      rw [isUnitaryCircuit_query] at h
      have hu := compute_unitary F G x₀
      exact ⟨hu, conjTranspose_mem_unitaryGroup hu, ih h⟩

open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-- The depth-`k` word used by the search performs exactly `k` bit evaluations
for phase kickback, excluding the separate measured-candidate check. -/
theorem depth_resources (F : X → Bool) (G : (X → Bool) → R → X) (x₀ : X)
    (A : Matrix R R ℂ) (hA : A ∈ unitaryGroup R ℂ) (r : R) (k : ℕ) :
    let C := preparedAACircuit A r k
    let W := LiftCircuit (expand F G x₀ C)
    IsUnitaryCircuit W ∧ QueryCount W = k ∧ GateCount W = GateCount C + 2 * k := by
  intro C W
  have hp := prepared_aa_actual_circuit A r (goodSeeds F G) k hA
  obtain ⟨hq, hg⟩ := counts F G x₀ C
  exact ⟨legal F G x₀ C hp.1, hq.trans hp.2.1, hg.trans (by rw [show QueryCount C = k from hp.2.1])⟩

end Qatlib.Papers.QCounting98.MainResults.Heuristic
