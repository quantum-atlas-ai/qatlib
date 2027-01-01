/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Access.Kickback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Translating amplitude-estimation words to ordinary value queries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Access

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open AePaddingOutputTransport
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Papers.AmpEstBrass00.MainResults.Readout

variable {N M k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

/-- The complement option uses a fixed NOT on the answer wire after
the very same query. The choice of gates is independent of S. -/
def phaseStep (M : ℕ) (I : Type) [Fintype I] [DecidableEq I] (neg : Bool) :
    Circuit (Wires M I) :=
  [.gate (changeBasis M I),.query] ++
  (if neg then [.gate (bit M univ)] else []) ++ [.gate (changeBasis M I)]

def select (neg : Bool) (S : Finset I) := if neg then Sᶜ else S

theorem phase_action (neg : Bool) (S : Finset I) (ψ : QState (Wires M I)) :
    Run (bit M S) (phaseStep M I neg) ψ =
      ApplyGate (aeControlledGate M (preparedMark (select neg S))) ψ := by
  cases neg
  · exact kickback S ψ
  · simp only [phaseStep,select,ite_true,List.cons_append,List.nil_append,Run]
    rw [complement,kickback]

theorem phase_unitary (neg : Bool) : IsUnitaryCircuit (phaseStep M I neg) := by
  cases neg <;> simp [phaseStep,change_unitary,bit_unitary]

theorem phase_queries (neg : Bool) : QueryCount (phaseStep M I neg) = 1 := by
  cases neg <;> rfl

theorem phase_gates (neg : Bool) :
    GateCount (phaseStep M I neg) = if neg then 3 else 2 := by
  cases neg <;> rfl

/-- Replace each phase query by the above short circuit, preserving
the explicit Fourier and preparation gates in their original order. -/
def translate (neg : Bool) : Circuit (Wires M I) → Circuit (Wires M I)
  | [] => []
  | .query :: c => phaseStep M I neg ++ translate neg c
  | .gate U :: c => .gate U :: translate neg c

theorem run_translation (neg : Bool) (S : Finset I) (c : Circuit (Wires M I))
    (ψ : QState (Wires M I)) :
    Run (bit M S) (translate neg c) ψ =
      Run (aeControlledGate M (preparedMark (select neg S))) c ψ := by
  induction c generalizing ψ with
  | nil => rfl
  | cons g c ih =>
    cases g
    · rw [translate,Run,Run,ih]
    · rw [translate,run_append,phase_action,Run,ih]

theorem translate_unitary (neg : Bool) (c : Circuit (Wires M I))
    (hc : IsUnitaryCircuit c) : IsUnitaryCircuit (translate neg c) := by
  induction c with
  | nil => exact isUnitaryCircuit_nil
  | cons g c ih =>
    cases g
    · rw [isUnitaryCircuit_gate] at hc
      exact (isUnitaryCircuit_gate _ _).mpr ⟨hc.1,ih hc.2⟩
    · rw [translate,isUnitaryCircuit_append]
      exact ⟨phase_unitary neg,ih ((isUnitaryCircuit_query _).mp hc)⟩

theorem translate_cost (neg : Bool) (c : Circuit (Wires M I)) :
    QueryCount (translate neg c) = QueryCount c ∧
    GateCount (translate neg c) =
      GateCount c + (if neg then 3 else 2)*QueryCount c := by
  induction c with
  | nil => simp [translate,QueryCount,GateCount]
  | cons g c ih =>
    cases g
    · rw [translate,queryCount_gate,gateCount_gate,queryCount_gate,gateCount_gate,ih.1,ih.2]
      exact ⟨rfl, by ring⟩
    · rw [translate,queryCount_append,gateCount_append,phase_gates,phase_queries,
        queryCount_query,gateCount_query,ih.1,ih.2]
      exact ⟨by ring,by ring⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Access
