/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle

@[expose] public section

/-!
# Enabling a Boolean oracle by address

An address predicate known to the algorithm controls the exchange of the logical answer
and a spare qubit in the state `Plus`. An ordinary physical query between two such exchanges
acts on the logical answer at enabled addresses and on the invariant spare state elsewhere.
The simulation preserves all amplitudes, restores the spare state, and retains the exact
number of physical queries when compiled through a whole word.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery

namespace Qatlib.Concepts.QueryModelSpace.SpaceTransport

variable {I : Type*}

/-- Exchange the two answer registers at addresses enabled by the known predicate. -/
def enabledAnswerSwap (enabled : I → Bool) (p : (I × Bool) × Bool) : (I × Bool) × Bool :=
  if enabled p.1.1 then ((p.1.1, p.2), p.1.2) else p

/-- Applying the enabled exchange twice restores the whole basis label. -/
theorem enabled_answer_swap_involutive (enabled : I → Bool) :
    Function.Involutive (enabledAnswerSwap enabled) := by
  rintro ⟨⟨i, a⟩, b⟩
  cases h : enabled i <;> simp [enabledAnswerSwap, h]

variable [Fintype I] [DecidableEq I]

/-- One physical query, surrounded by two known exchange gates. The physical oracle
acts on the last Boolean factor and ignores the logical answer in its address. -/
noncomputable def enabledBitQuery (enabled : I → Bool) : Circuit ((I × Bool) × Bool) :=
  [Step.gate (permMatrix (enabledAnswerSwap enabled)), Step.query,
    Step.gate (permMatrix (enabledAnswerSwap enabled))]

/-- The exchanges are unitary and the block contains exactly one physical query. -/
theorem enabled_bit_query_resources (enabled : I → Bool) :
    IsUnitaryCircuit (enabledBitQuery enabled) ∧ QueryCount (enabledBitQuery enabled) = 1 := by
  exact ⟨by simp [enabledBitQuery, permMatrix_unitary (enabled_answer_swap_involutive enabled)],
    rfl⟩

/-- The enabled-query block applies the conjunction of the known predicate and the
oracle bit to an arbitrary logical state, returning the spare state unchanged. -/
theorem run_enabledBitQuery (enabled f : I → Bool) (ψ : QState (I × Bool)) :
    Run (BitOracleOn (fun p : I × Bool => f p.1)) (enabledBitQuery enabled) (TensorState ψ Plus) =
      TensorState (ApplyGate (BitOracleOn (fun i => enabled i && f i)) ψ) Plus := by
  funext p
  rcases p with ⟨⟨i, a⟩, b⟩
  simp only [enabledBitQuery, run_gate, run_query, run_nil,
    applyGate_permMatrix (enabled_answer_swap_involutive enabled), applyGate_bitOracleOn,
    BitFlip, TensorState]
  cases he : enabled i <;> cases hf : f i <;> cases a <;> cases b <;>
    simp [enabledAnswerSwap, he, hf, Plus, Hadamard]

/-- Replace each logical query by an enabled-query block and tensor ordinary gates with
the identity on the spare qubit. -/
noncomputable def enableBitQueries (enabled : I → Bool) :
    Circuit (I × Bool) → Circuit ((I × Bool) × Bool)
  | [] => []
  | Step.gate U :: C => Step.gate (LiftGate U) :: enableBitQueries enabled C
  | Step.query :: C => enabledBitQuery enabled ++ enableBitQueries enabled C

/-- Compiling a word with an enabled address predicate preserves its query count exactly. -/
theorem queryCount_enableBitQueries (enabled : I → Bool) (C : Circuit (I × Bool)) :
    QueryCount (enableBitQueries enabled C) = QueryCount C := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | gate U => simp [enableBitQueries, ih]
    | query =>
      rw [enableBitQueries, queryCount_append, (enabled_bit_query_resources enabled).2,
        ih, queryCount_query, Nat.add_comm]

/-- Compiling a unitary word leaves every explicit gate unitary. -/
theorem isUnitaryCircuit_enableBitQueries (enabled : I → Bool) {C : Circuit (I × Bool)}
    (hC : IsUnitaryCircuit C) : IsUnitaryCircuit (enableBitQueries enabled C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons s C ih =>
    cases s with
    | gate U =>
      obtain ⟨hU, htail⟩ := (isUnitaryCircuit_gate U C).mp hC
      rw [enableBitQueries, isUnitaryCircuit_gate]
      exact ⟨liftGate_unitary hU, ih htail⟩
    | query =>
      rw [enableBitQueries, isUnitaryCircuit_append]
      exact ⟨(enabled_bit_query_resources enabled).1, ih ((isUnitaryCircuit_query C).mp hC)⟩

/-- The whole physical word has the same logical run as the enabled Boolean oracle,
and the spare answer is still in `Plus`. -/
theorem run_enableBitQueries (enabled f : I → Bool) (C : Circuit (I × Bool))
    (ψ : QState (I × Bool)) :
    Run (BitOracleOn (fun p : I × Bool => f p.1)) (enableBitQueries enabled C) (TensorState ψ Plus) =
      TensorState (Run (BitOracleOn (fun i => enabled i && f i)) C ψ) Plus := by
  induction C generalizing ψ with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | gate U =>
      simp only [enableBitQueries, run_gate, applyGate_liftGate]
      exact ih _
    | query =>
      simp only [enableBitQueries, run_append, run_enabledBitQuery, run_query]
      exact ih _

/-- Ignoring the spare answer preserves the Born probability of a logical basis event. -/
theorem measureProb_run_enableBitQueries (enabled f : I → Bool) (C : Circuit (I × Bool))
    (ψ : QState (I × Bool)) (S : Finset (I × Bool)) :
    MeasureProb (Run (BitOracleOn (fun p : I × Bool => f p.1))
      (enableBitQueries enabled C) (TensorState ψ Plus)) (S ×ˢ Finset.univ) =
      MeasureProb (Run (BitOracleOn (fun i => enabled i && f i)) C ψ) S := by
  rw [run_enableBitQueries, measureProb_tensorState_left normalized_plus]

/-- Starting the logical answer in `Minus` gives the enabled phase-oracle execution.
Both answer registers are returned in their initial states. -/
theorem run_enablePhaseQueries (enabled f : I → Bool) (C : Circuit I) (ψ : QState I) :
    Run (BitOracleOn (fun p : I × Bool => f p.1)) (enableBitQueries enabled (LiftCircuit C))
      (TensorState (TensorState ψ Minus) Plus) =
    TensorState (TensorState (Run (PhaseOracle (fun i => enabled i && f i)) C ψ) Minus) Plus := by
  rw [run_enableBitQueries, run_liftCircuit_bitOracleOn]

end Qatlib.Concepts.QueryModelSpace.SpaceTransport
