/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverSearch97.MainResults.CorrectedProgram
public import Qatlib.Papers.GroverSearch97.MainResults.InitializationOracle

@[expose] public section

/-!
# Local Grover search with a coherent membership bit

The initialized local program of [Grover1997], Sections 3–5, can use a reversible membership
query on the data wires while leaving the reflection scratch register out of the query predicate.
Two one-qubit gates prepare the answer wire for phase kickback. Every compiled diffusion step
retains its original local gate count and the final state factors with clean reflection scratch.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SearchStopping.KnownCount

namespace Qatlib.Papers.GroverSearch97.MainResults

local notation "Ket" => Qatlib.Foundations.PureStateMath.Ket

/-- The padded data register used by the compiled zero-state reflection. -/
abbrev SearchRegister (n : ℕ) := Reg (n + (n - 1))

/-- The reversible membership query reads only the data wires and XORs into the answer wire. -/
def localMembershipOracle (n : ℕ) (w : Reg n) :
    Matrix (SearchRegister n × Bool) (SearchRegister n × Bool) ℂ :=
  BitOracleOn (fun z => decide ((reflectionSplit n z).1 = w))

/-- Prepare the answer wire using X then H, and lift the local Grover circuit to that wire. -/
def localBitSearch (n k : ℕ) : Circuit (SearchRegister n × Bool) :=
  [Step.gate (TensorGate 1 PauliX), Step.gate (TensorGate 1 Hadamard)] ++
    LiftCircuit (localPreparedAACircuit n (localHadamardReflectionSteps n) k)

/-- The initial data and reflection scratch wires are zero, as is the answer wire. -/
def localBitInput (n : ℕ) : QState (SearchRegister n × Bool) :=
  TensorState (reflectionEmbed n (Ket (ZeroStr n))) (Ket false)

/-- Read the data wires while summing over reflection scratch and the answer wire. -/
def localBitReadout (n : ℕ) (w : Reg n) : Finset (SearchRegister n × Bool) :=
  (Finset.univ.filter fun z => (reflectionSplit n z).1 = w) ×ˢ Finset.univ

/-- The phase seen by the data and scratch registers is the lifted data-only reflection. -/
private theorem local_membership_phase (n : ℕ) (w : Reg n) :
    PhaseOracle (fun z : SearchRegister n => decide ((reflectionSplit n z).1 = w)) =
      reflectionLift n (SetOracle {w}) := by
  ext i j
  change PhaseOracle (fun z : SearchRegister n => decide ((reflectionSplit n z).1 = w)) i j =
    TensorGate (SetOracle {w}) 1 (reflectionSplit n i) (reflectionSplit n j)
  rw [tensorGate_apply]
  by_cases hij : i = j
  · subst j
    simp [PhaseOracle, SetOracle]
  · have hsplit : reflectionSplit n i ≠ reflectionSplit n j :=
      fun h => hij ((reflectionSplit n).injective h)
    rw [PhaseOracle, Matrix.diagonal_apply_ne _ hij]
    by_cases hdata : (reflectionSplit n i).1 = (reflectionSplit n j).1
    · have hscratch : (reflectionSplit n i).2 ≠ (reflectionSplit n j).2 :=
        fun h => hsplit (Prod.ext hdata h)
      simp [hscratch]
    · simp [SetOracle, PhaseOracle, Matrix.diagonal_apply_ne _ hdata]

/-- Every scheduled iteration costs one membership call, with the same local diffusion
compilation as in the phase-query program, plus two gates for the answer preparation. -/
theorem local_bit_search_run (n k : ℕ) (w : Reg n) :
    Run (localMembershipOracle n w) (localBitSearch n k) (localBitInput n) =
      TensorState (reflectionEmbed n (GroverState {w} k)) Minus ∧
    QueryCount (localBitSearch n k) = k ∧
    GateCount (localBitSearch n k) ≤ (34 * k + 1) * n + 2 ∧
    IsUnitaryCircuit (localBitSearch n k) := by
  obtain ⟨hrun, hquery, hgate, hunitary⟩ :=
    Qatlib.Papers.GroverSearch96.MainResults.local_source_grover_state_and_cost n k {w}
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [localBitSearch, localBitInput, localMembershipOracle, run_append, run_gate, run_gate,
      run_nil, applyGate_tensorGate, applyGate_tensorGate, applyGate_one, applyGate_one,
      applyGate_pauliX_ket, Bool.not_false, applyGate_hadamard_ket_true,
      run_liftCircuit_bitOracleOn, local_membership_phase, hrun]
  · rw [localBitSearch, queryCount_append, queryCount_liftCircuit, hquery]
    simp only [queryCount_gate, queryCount_nil, Nat.zero_add]
  · rw [localBitSearch, gateCount_append, gateCount_liftCircuit]
    simp only [gateCount_gate, gateCount_nil]
    omega
  · rw [localBitSearch, isUnitaryCircuit_append, isUnitaryCircuit_gate, isUnitaryCircuit_gate]
    exact ⟨⟨tensorGate_unitary (Submonoid.one_mem _) pauliX_unitary,
      tensorGate_unitary (Submonoid.one_mem _) hadamard_unitary, isUnitaryCircuit_nil⟩,
      hunitary.lift⟩

/-- For at least two data qubits, the same initialized local bit-query circuit has the PRL
square-root stopping bound and finds every unique mark with probability strictly above one half.
The bound includes the two answer gates, and the output restores all `n - 1` reflection scratch
wires to zero while the answer wire factors as `Minus`. -/
theorem corrected_local_bit_search (n : ℕ) (hn : 2 ≤ n) :
    ∃ k : ℕ, (k : ℝ) < Real.sqrt (2 ^ n : ℝ) ∧
      (k : ℝ) ≤ Real.pi / 4 * Real.sqrt (2 ^ n : ℝ) ∧
      QueryCount (localBitSearch n k) = k ∧
      GateCount (localBitSearch n k) ≤ (34 * k + 1) * n + 2 ∧
      IsUnitaryCircuit (localBitSearch n k) ∧ Normalized (localBitInput n) ∧
      ∀ w : Reg n,
        Run (localMembershipOracle n w) (localBitSearch n k) (localBitInput n) =
          TensorState (reflectionEmbed n (GroverState {w} k)) Minus ∧
        Normalized (Run (localMembershipOracle n w) (localBitSearch n k) (localBitInput n)) ∧
        (1 / 2 : ℝ) < MeasureProb
          (Run (localMembershipOracle n w) (localBitSearch n k) (localBitInput n))
          (localBitReadout n w) := by
  obtain ⟨k, hk, hq, _, _, _, hi, hphase⟩ :=
    Qatlib.Papers.GroverSearch97.MainResults.corrected_initialized_search n hn
  obtain ⟨_, hquery, hgate, hunitary⟩ := local_bit_search_run n k (ZeroStr n)
  refine ⟨k, hk, hq, hquery, hgate, hunitary, normalized_tensorState hi (normalized_ket _), ?_⟩
  intro w
  obtain ⟨hphaseRun, hnorm, hsuccess⟩ := hphase w
  have hbit := (local_bit_search_run n k w).1
  refine ⟨hbit, ?_, ?_⟩
  · rw [hbit, ← hphaseRun]
    exact normalized_tensorState hnorm normalized_minus
  · rw [hbit, localBitReadout, measureProb_tensorState_left normalized_minus, ← hphaseRun]
    exact hsuccess

end Qatlib.Papers.GroverSearch97.MainResults
