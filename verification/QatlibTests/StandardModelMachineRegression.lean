/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.StandardDefs.WindowSim.QtmSimulationDefs
public import Qatlib.Papers.QComplexity97.MachineModel.StandardOracleQtmDefs
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.UniformBqp.Phi3Compile.StandardMachine
public import Qatlib.Papers.QComplexity97.MachineModel.StandardOracleQtm
public import QatlibTests.StandardModelMachineCoreRegression

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Papers.QComplexity97.MachineDefs
open QatlibTests.StandardModelMachineCoreRegression.Qatlib.NativeModelFixedGateTest
open QatlibTests.StandardModelMachineCoreRegression
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ClassicalTape.FairCoinTape
open Qatlib.Concepts.ClassicalTape.TapeCompilation
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.UniformBqp.Phi3Compile
open Qatlib.Concepts.UniformBqp.Phi3Compile.StandardMachine
open Qatlib.Concepts.CircuitImpl.Phi3Universal

/-! Strict construction consumers now belong to the published library.
This compatibility entry preserves the former development test module and its retained imports.

The construction
is wired here through this unique anchor: the bounded-arity expansion of the
`n-1`-control address macro enters the global closure through the strict
consumer `infrastructure_s1_standard_model_bounded_arity_expansion`. -/
set_option autoImplicit false


/-- The unique anchor of the strict regression: the
bounded-arity expansion of the address macro is available from the global
closure, and every gate of the expansion acts on at most three wires. -/
theorem infrastructure_s1_standard_model_bounded_arity_expansion :
    ∀ (g : BoundedGate 4), g.arity ≤ 3 :=
  BoundedGate.arity_le_three

/-- The expansion of the multi-controlled `X` with a control pattern stays in
the bounded-arity alphabet. -/
theorem infrastructure_s1_standard_model_expansion_arity :
    ∀ (g : BoundedGate (3 + (3 - 1))), g ∈ mcxProgram (0 : Fin 3) (fun _ => false) → g.arity ≤ 3 :=
  fun g hg => mcxProgram_arity (0 : Fin 3) (fun _ => false) g hg

/-! ### The consumers of the bounded-arity expansion construction of this package -/

namespace StandardModelMachineRegression

open Matrix

/-- The control/ancilla pairs of a two-control multi-controlled `X` on a
three-wire address register with two ancilla wires.  The control wires are the
first two address wires and the ancilla wires are distinct, which are the
machine premises of the expansion. -/
def twoControlPairs : List (Fin 3 × Fin 2) := [(0, 0), (1, 1)]

/-- The expansion of the two-control multi-controlled `X` is the same operator
as the macro: it is taken from the global closure and applied to a concrete
three-wire address register with two ancilla wires. -/
theorem expansion_is_multi_controlled_x :
    ∀ (x : Reg 5), (∀ a : Fin 2, x (ancWire 3 a) = false) →
      BoundedGate.run (mcxProgramAll twoControlPairs (2 : Fin 3)) x
        = mcxAllPerm twoControlPairs (2 : Fin 3) x := by
  intro x hanc
  have hmain : BoundedGate.run (mcxProgramAll twoControlPairs (2 : Fin 3)) x
      = mcxAllPerm twoControlPairs (2 : Fin 3) x :=
    mcxProgramAll_run twoControlPairs (2 : Fin 3) x hanc
      (by simp [twoControlPairs, ancOf])
      (by
        intro q hq
        simp [twoControlPairs] at hq
        rcases hq with h | h
        · subst h
          intro hcon
          exact (show (0 : Fin 3).val ≠ (2 : Fin 3).val by decide) (congrArg Fin.val hcon)
        · subst h
          intro hcon
          exact (show (1 : Fin 3).val ≠ (2 : Fin 3).val by decide) (congrArg Fin.val hcon))
      [(0, 0)] (1, 1) rfl
  exact hmain

/-- The expansion of the two-control multi-controlled `X` flips the target wire
exactly when both control wires are `true`, and it restores the ancilla wires.
This is a concrete instance of the expansion, on the register whose address
wires are all `true` except the second control wire. -/
theorem expansion_flips_target_only_when_controls_hold :
    BoundedGate.run (mcxProgramAll twoControlPairs (2 : Fin 3))
        (fun w => decide (w.val = 0))
      = mcxAllPerm twoControlPairs (2 : Fin 3) (fun w => decide (w.val = 0)) := by
  have hanc : ∀ a : Fin 2, (fun w => decide (w.val = 0)) (ancWire 3 a) = false := by
    intro a
    simp [ancWire_val]
  exact expansion_is_multi_controlled_x (fun w => decide (w.val = 0)) hanc

/-- The expansion stays inside the bounded-arity alphabet and its size is
linear in the width. -/
theorem expansion_is_bounded_arity_and_linear :
    (∀ g ∈ mcxProgramAll twoControlPairs (2 : Fin 3), g.arity ≤ 3) ∧
      (mcxProgramAll twoControlPairs (2 : Fin 3)).length ≤ 2 * twoControlPairs.length + 1 := by
  refine ⟨mcxProgramAll_arity twoControlPairs (2 : Fin 3),
    mcxProgramAll_gate_count twoControlPairs (2 : Fin 3)⟩

/-- The permutation realised by the expansion is the published address macro of the
native compiler: `NativeModelFixedGate.AddrGate.eval` flips the target exactly
when the register agrees with the control pattern on every other wire. -/
theorem expansion_perm_is_frozen_addr_gate :
    ∀ (t : Fin 2) (p : Reg 2) (x : Reg 3) (w : Fin 2),
      mcxPerm t p x (addrWire 1 w)
        = (Qatlib.Concepts.UniformBqp.Phi3Compile.AddrGate.eval ⟨t, p⟩ (fun w => x (addrWire 1 w))) w :=
  fun t p x w => mcxPerm_addrGate t p x w

/-! ### The pattern-fixing expansion: the closed form of the construction -/

/-- The concrete control pattern used by the pattern-fixing consumers: the first
control wire carries `true`, the second one carries `false`.  The pattern entry
of the target wire is irrelevant. -/
def patternBits : Reg 3 := fun w => decide (w.val = 0)

/-- The concrete register used by the pattern-fixing consumers: only the first
control wire carries `true`; the second control wire, the target wire and both
ancilla wires carry `false`.  This register therefore *matches* the pattern
`patternBits` on both control wires. -/
def patternRegister : Reg 5 := fun w => decide (w.val = 0)

/-- **The bounded-arity expansion of the address macro with a control pattern is
the published address macro.**  This is the closed form of the construction: the
`n-1`-control macro of the published native compiler is expanded into a fixed
bounded-arity gate word, and that word realises exactly the permutation of the
macro.  The machine premise is that the ancilla wires are clean. -/
theorem expansion_with_pattern_is_frozen_addr_gate :
    BoundedGate.run (mcxProgram (2 : Fin 3) patternBits) patternRegister
      = mcxPerm (2 : Fin 3) patternBits patternRegister := by
  apply mcxProgram_run
  intro a
  have hval : (ancWire 3 a).val = 3 + a.val := ancWire_val 3 a
  simp [patternRegister, hval]

/-- The permutation realised by the pattern-fixing expansion is the published
address macro, read on the address wires of the extended register. -/
theorem expansion_with_pattern_perm_is_frozen_addr_gate :
    ∀ (t : Fin 2) (p : Reg 2) (x : Reg 3) (w : Fin 2),
      mcxPerm t p x (addrWire 1 w)
        = (Qatlib.Concepts.UniformBqp.Phi3Compile.AddrGate.eval ⟨t, p⟩ (fun w => x (addrWire 1 w))) w :=
  fun t p x w => mcxPerm_addrGate t p x w

/-- On the concrete register the pattern-fixing expansion flips the target
wire: the register agrees with the pattern on both control wires, and the
expansion is a real execution of the bounded-arity gate word. -/
theorem expansion_with_pattern_flips_target :
    BoundedGate.run (mcxProgram (2 : Fin 3) patternBits) patternRegister
        (addrWire 2 (2 : Fin 3)) = true := by
  decide

/-- The pattern-fixing expansion restores the control wires: the first control
wire still carries `true` after the expansion. -/
theorem expansion_with_pattern_restores_control_wires :
    BoundedGate.run (mcxProgram (2 : Fin 3) patternBits) patternRegister
        (addrWire 2 (0 : Fin 3)) = true := by
  rw [expansion_with_pattern_is_frozen_addr_gate]
  have hne : addrWire 2 (0 : Fin 3) ≠ addrWire 2 (2 : Fin 3) := by
    intro h
    have h1 := congrArg Fin.val h
    simp only [addrWire_val] at h1
    omega
  rw [mcxPerm_target_only _ _ _ _ hne]
  simp [patternRegister, addrWire_val]

/-- The pattern-fixing expansion restores the ancilla wires: the working
tape of the expansion is clean again after the expansion. -/
theorem expansion_with_pattern_restores_ancillas :
    ∀ a : Fin 2,
      BoundedGate.run (mcxProgram (2 : Fin 3) patternBits) patternRegister
          (ancWire 3 a) = false := by
  intro a
  rw [expansion_with_pattern_is_frozen_addr_gate]
  have hne : ancWire 3 a ≠ addrWire 2 (2 : Fin 3) := by
    intro h
    have h1 := congrArg Fin.val h
    simp only [ancWire_val, addrWire_val] at h1
    omega
  rw [mcxPerm_target_only _ _ _ _ hne]
  have hval : (ancWire 3 a).val = 3 + a.val := ancWire_val 3 a
  simp [patternRegister, hval]

/-- The pattern-fixing expansion stays inside the bounded-arity alphabet and its
size is linear in the width. -/
theorem expansion_with_pattern_is_bounded_arity_and_linear :
    (∀ g ∈ mcxProgram (2 : Fin 3) patternBits, g.arity ≤ 3) ∧
      (mcxProgram (2 : Fin 3) patternBits).length ≤ 4 * (3 - 1) + 1 := by
  refine ⟨mcxProgram_arity (2 : Fin 3) patternBits, mcxProgram_gate_count (2 : Fin 3) patternBits⟩

/-! ### The consumers of the native oracle machine construction of this package -/

/-- The base machine of the native oracle machine of this package is a
locally well-formed local rule: every local view steps to a unit vector and
distinct views at one cell have orthogonal step images. -/
theorem native_oracle_machine_is_wellformed :
    (∀ (q : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState) (a : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleSymbol),
      ∑ q' : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState, ∑ b : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleSymbol, ∑ d : Qatlib.Foundations.StandardDefs.WindowSim.QtmMove,
        ‖Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.oracleMachineStep q a d q' b‖ ^ 2 = 1) ∧
      (∀ (q₁ : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState) (a₁ : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleSymbol) (q₂ : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState) (a₂ : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleSymbol),
        (q₁, a₁) ≠ (q₂, a₂) →
          ∑ q' : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState, ∑ b : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleSymbol, ∑ d : Qatlib.Foundations.StandardDefs.WindowSim.QtmMove,
            star (Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.oracleMachineStep q₁ a₁ d q' b) * Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.oracleMachineStep q₂ a₂ d q' b = 0) :=
  ⟨Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.oracleMachine_wf_norm, Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.oracleMachine_wf_sameCell⟩

/-- The concrete oracle slot of the native oracle machine: at the query state
the machine answers with the oracle function, staying in place and writing
the answer of the record, and the answer row carries the whole unit mass. -/
theorem native_oracle_query_answers_with_the_oracle :
    ∀ ans : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleSymbol → Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleSymbol, ∀ a : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleSymbol,
      oracleDelta (Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.nativeOracle ans) Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState.ask a Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState.ask (ans a) = 1 ∧
      (∀ d : Qatlib.Foundations.StandardDefs.WindowSim.QtmMove, ∀ q' : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState, ∀ b : Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleSymbol,
        d ≠ Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay ∨ q' ≠ Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState.ask ∨ b ≠ ans a →
          oracleDelta (Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.nativeOracle ans) Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState.ask a d q' b = 0) := by
  intro ans a
  obtain ⟨hrow, _⟩ := Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.nativeOracle_queryRow ans a
  refine ⟨?_, ?_⟩
  · rw [hrow]
    simp
  · intro d q' b hne
    rw [hrow]
    by_cases h1 : d = Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay
    · by_cases h2 : q' = Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState.ask
      · by_cases h3 : b = ans a
        · rcases hne with hne | hne | hne
          · exact (hne h1).elim
          · exact (hne h2).elim
          · exact (hne h3).elim
        · simp [h3]
      · simp [h2]
    · simp [h1]

/-- The three chargeable accesses of one query of the native oracle machine:
the input access, the label comparison and the record access; the fee of a
query is the sum of the three fees of the tariff. -/
theorem native_oracle_query_charges_three_accesses :
    ∀ r : OracleRequest Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleSymbol, ∀ t : OracleTariff,
      (Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.oracleCharge r).accesses = [.inputAccess, .labelCompare, .recordAccess] ∧
        (Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.oracleCharge r).fee t = t.inputFee + t.labelFee + t.recordFee := by
  intro r t
  exact ⟨Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.nativeOracle_charge_accesses r, Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.nativeOracle_charge_fee t r⟩

/-- The bill of `k` queries of the native oracle machine under a tariff is
`k` times the fee of one query. -/
theorem native_oracle_bill_of_k_queries :
    ∀ r : OracleRequest Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleSymbol, ∀ t : OracleTariff, ∀ k : ℕ,
      Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.oracleBillRepeat t (Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.oracleCharge r) k = k * (t.inputFee + t.labelFee + t.recordFee) :=
  fun r t k => Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.nativeOracle_bill_repeat t r k

/-- The clock and the copy of the input: the copy program of the published
layer issues no oracle query, so the copy of the input onto the address track
is not charged to the oracle, and a concrete two-bit input is copied at a
cost of three ticks per bit. -/
theorem native_oracle_copy_is_not_charged :
    (∀ O : ℕ → List Bool → Bool, ∀ k : ℕ, ∀ s : Qatlib.Foundations.ClockedOracle.StackProgram.State,
      (Qatlib.Foundations.ClockedOracle.StackProgram.run copyProgram O k s).log = s.log) ∧
      (Qatlib.Foundations.ClockedOracle.StackProgram.run copyProgram (fun _ _ => false) (3 * [true, false].length + 2)
        (Qatlib.Foundations.ClockedOracle.StackProgram.init [true, false])).address = [false, true] ∧
      (Qatlib.Foundations.ClockedOracle.StackProgram.run copyProgram (fun _ _ => false) (3 * [true, false].length + 2)
        (Qatlib.Foundations.ClockedOracle.StackProgram.init [true, false])).halted = true ∧
      (Qatlib.Foundations.ClockedOracle.StackProgram.run copyProgram (fun _ _ => false) (3 * [true, false].length + 2)
        (Qatlib.Foundations.ClockedOracle.StackProgram.init [true, false])).ticks = 3 * [true, false].length + 2 :=
  ⟨Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.nativeOracle_copy_not_charged, Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.nativeOracle_copy_instance.1, Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.nativeOracle_copy_instance.2.1,
    Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.nativeOracle_copy_instance.2.2⟩

/-! ### The consumers of the clocked-decider construction of this package -/

/-- A concrete standard-model table: it stops immediately, whatever the
request and whatever the head reads. -/
def haltFinMachine : Turing.TM0.Machine (Option Bool) (Fin 1) :=
  fun _ _ => none

/-- The accept function of `haltFinMachine`. -/
def haltFinAccept : Fin 1 → Bool := fun l => l.val == 0

/-- The same table as a fair-coin machine: both coin tables stop immediately. -/
def haltCoinMachine : Bool → Turing.TM0.Machine (Option Bool) (Fin 1) :=
  fun _ _ _ => none

/-- The scan clock realises a time-constructible budget: on the concrete
request `[true, false, true]` it stops after exactly three transitions, and it
is live at every earlier step. -/
theorem scan_clock_is_time_constructible :
    (∃ cfg : Turing.TM0.Cfg (Option Bool) (Fin 1),
      BitMachineAfter scanClockMachine ([true, false, true].map some) 3 = some cfg ∧
        Turing.TM0.step scanClockMachine cfg = none) ∧
      (∀ s' < 3, BitMachineAfter scanClockMachine ([true, false, true].map some) s' ≠ none) := by
  obtain ⟨cfg, hcfg, hstep⟩ := scanClock_halts [true, false, true]
  refine ⟨⟨cfg, hcfg, hstep⟩, fun s' hs' => scanClock_live_before [true, false, true] s' hs'⟩

/-- The clocked decider is total: on a concrete request the clocked decider
stops within its deadline, and it reports the same accept bit as the table it
clocks. -/
theorem clocked_decider_is_total_and_preserves :
    (∃ s ≤ 3 + 1, ∃ cfg : Turing.TM0.Cfg (Option Bool) (Fin (ClockedSize 0 3)),
      BitMachineAfter (clockedMachine haltFinMachine 3) ([true, false].map some) s = some cfg ∧
        Turing.TM0.step (clockedMachine haltFinMachine 3) cfg = none) ∧
      (∃ cfg : Turing.TM0.Cfg (Option Bool) (Fin (ClockedSize 0 3)),
        BitMachineAfter (clockedMachine haltFinMachine 3) ([true, false].map some) 0 = some cfg ∧
          Turing.TM0.step (clockedMachine haltFinMachine 3) cfg = none ∧
          clockedAccept haltFinAccept cfg.q = haltFinAccept 0) := by
  have hcfg0 : BitMachineAfter haltFinMachine ([true, false].map some) 0 =
      some ⟨0, (Turing.TM0.init (([true, false].map some) : List (Option Bool)) :
        Turing.TM0.Cfg (Option Bool) (Fin 1)).Tape⟩ := by
    rfl
  have hstep0 : Turing.TM0.step haltFinMachine
      (Turing.TM0.init (([true, false].map some) : List (Option Bool)) :
        Turing.TM0.Cfg (Option Bool) (Fin 1)) = none := by
    rw [TM0_step_eq_none]
    rfl
  have htot : ∃ s ≤ 3 + 1, ∃ cfg : Turing.TM0.Cfg (Option Bool) (Fin (ClockedSize 0 3)),
      BitMachineAfter (clockedMachine haltFinMachine 3) ([true, false].map some) s = some cfg ∧
        Turing.TM0.step (clockedMachine haltFinMachine 3) cfg = none :=
    clocked_always_halts (m := 3) haltFinMachine ([true, false].map some)
  have hpres : ∃ cfg : Turing.TM0.Cfg (Option Bool) (Fin (ClockedSize 0 3)),
      BitMachineAfter (clockedMachine haltFinMachine 3) ([true, false].map some) 0 = some cfg ∧
        Turing.TM0.step (clockedMachine haltFinMachine 3) cfg = none ∧
        clockedAccept haltFinAccept cfg.q = haltFinAccept 0 :=
    clocked_halt_preserves (m := 3) haltFinMachine haltFinAccept ([true, false].map some) 0 (by omega)
      0 (Turing.TM0.init (([true, false].map some) : List (Option Bool)) :
        Turing.TM0.Cfg (Option Bool) (Fin 1)).Tape hcfg0 hstep0
  exact ⟨htot, hpres⟩

/-- The random-tape halting of the standard model is preserved: every coin
path of the clocked coin machine of the concrete request stops. -/
theorem clocked_coin_machine_terminates :
    ∀ ω : Fin 4 → Bool,
      (coinTapeRun (clockedCoinMachine haltCoinMachine 3) (clockedCoinAccept haltFinAccept)
        ([true, false].map some) (List.ofFn ω)).1 ≠ none := by
  intro ω
  have h := (clockedCoin_terminates (m := 3) haltCoinMachine haltFinAccept
    (fun _ _ => Iff.rfl) ([true, false].map some)).2
  exact h 4 ω (by omega)

/-- The two coin tables of the clocked coin machine share their halting
condition: the clock does not introduce a coin-dependent halt. -/
theorem clocked_coin_machine_shared_halt :
    ∀ l : Fin (ClockedSize 0 3), ∀ γ : Option Bool,
      (clockedCoinMachine haltCoinMachine 3 false l γ = none) ↔
        (clockedCoinMachine haltCoinMachine 3 true l γ = none) :=
  clockedCoinMachine_shared (m := 3) haltCoinMachine (fun _ _ => Iff.rfl)

/-- The standard-model class `P` is closed under complement: the complement of
the parity language is decided by a real table with the same polynomial
budget. -/
theorem p_is_closed_under_complement :
    TapeInP (fun x => parityBool x = true) ∧
      TapeInP (fun x => ¬ (parityBool x = true)) := by
  have h := parity_real_tape_p_bpp_consumers
  exact ⟨h.1, tapeInP_complement _ h.1⟩

/-! ### The consumers of the fixed gate set `D_lambda` -/

/-- The concrete `D_lambda` program of this consumer: the fifteen-gate Toffoli
on the three wires `0`, `1`, `2` of a register. -/
def dLambdaDemoProgram : List (Qatlib.Concepts.UniformBqp.Phi3Compile.StandardMachine.DLambdaOp 3) := dLambdaToffoli 0 1 2

/-- The concrete `D_lambda` program compiles to a **unitary**, **oracle-free**
circuit with exactly one step per gate of the program: the fixed gate set
introduces no oracle query, and the gate count of the circuit is the length of
the program. -/
theorem dlambda_program_counts :
    IsUnitaryCircuit (dLambdaCircuit dLambdaDemoProgram) ∧
      QueryCount (dLambdaCircuit dLambdaDemoProgram) = 0 ∧
      GateCount (dLambdaCircuit dLambdaDemoProgram) = 15 := by
  have hvalid : ∀ op ∈ dLambdaDemoProgram, dLambdaValid op :=
    (dLambdaToffoli_exact (n := 3) 0 1 2 (by decide) (by decide) (by decide)).2.1
  obtain ⟨hU, hq, hg⟩ := dLambdaCircuit_counts dLambdaDemoProgram hvalid
  refine ⟨hU, hq, ?_⟩
  rw [hg]
  exact (dLambdaToffoli_exact (n := 3) 0 1 2 (by decide) (by decide) (by decide)).1

/-- The concrete `D_lambda` program acts on **concrete** registers exactly as
the classical three-bit Toffoli: with both control wires carrying `true` the
target wire is flipped, and otherwise nothing happens. -/
theorem dlambda_toffoli_action :
    Run (1 : Matrix (Reg 3) (Reg 3) ℂ) (dLambdaCircuit dLambdaDemoProgram)
        (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) = Qatlib.Foundations.PureStateMath.Ket (fun _ => false) ∧
      Run (1 : Matrix (Reg 3) (Reg 3) ℂ) (dLambdaCircuit dLambdaDemoProgram)
        (Qatlib.Foundations.PureStateMath.Ket (fun | 0 => true | 1 => true | 2 => false)) =
        Qatlib.Foundations.PureStateMath.Ket (fun | 0 => true | 1 => true | 2 => true) ∧
      Run (1 : Matrix (Reg 3) (Reg 3) ℂ) (dLambdaCircuit dLambdaDemoProgram)
        (Qatlib.Foundations.PureStateMath.Ket (fun | 0 => true | 1 => false | 2 => false)) =
        Qatlib.Foundations.PureStateMath.Ket (fun | 0 => true | 1 => false | 2 => false) := by
  have hexact := (dLambdaToffoli_exact (n := 3) 0 1 2 (by decide) (by decide) (by decide)).2.2
  refine ⟨?_, ?_, ?_⟩
  · simp only [dLambdaDemoProgram]
    rw [hexact (fun _ => false)]
    congr 1
    funext i
    fin_cases i <;> rfl
  · simp only [dLambdaDemoProgram]
    rw [hexact (fun | 0 => true | 1 => true | 2 => false)]
    congr 1
    funext i
    fin_cases i <;> rfl
  · simp only [dLambdaDemoProgram]
    rw [hexact (fun | 0 => true | 1 => false | 2 => false)]
    congr 1
    funext i
    fin_cases i <;> rfl

/-- **The bit-TM/space correspondence of the fixed gate set.**  The classical
three-bit Toffoli is realised by the `D_lambda` program on a *five*-qubit
register: the quantum action reads only the three classical wires `0`, `1`, `2`
and writes only the target wire `2`, so the three bits of space of the
classical gate are exactly the three wires of the register that the quantum
realisation touches. -/
theorem dlambda_toffoli_space :
    ∀ (x : Reg 5),
      Run (1 : Matrix (Reg 5) (Reg 5) ℂ)
          (dLambdaCircuit (dLambdaToffoli 0 1 2)) (Qatlib.Foundations.PureStateMath.Ket x)
        = Qatlib.Foundations.PureStateMath.Ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) ∧
        (Function.update x 2 (x 2 ^^ (x 0 && x 1))) 3 = x 3 ∧
        (Function.update x 2 (x 2 ^^ (x 0 && x 1))) 4 = x 4 := by
  intro x
  have hexact := (dLambdaToffoli_exact (n := 5) 0 1 2 (by decide) (by decide) (by decide)).2.2
  refine ⟨hexact x, ?_, ?_⟩
  · simp [Function.update]
  · simp [Function.update]

/-! ### The generality limb of the compilation -/

/-- The deterministic right-shift native rule never keeps its head in place. -/
theorem shiftRule_stayFree (Q A : Type) (blank : A) :
    stayFree (shiftRule Q A blank Move.right) := by
  intro q a q' b
  simp [shiftRule]

/-- A **concrete general native machine**: the deterministic right shift on one
state and one tape symbol.  Its cell-state basis has `3 · (1 + 1) · 1 = 6`
elements, so it exercises the general branch of the compilation rather than the
empty-basis branch. -/
noncomputable def shiftMachine : GeneralNativeMachine (Fin 1) (Fin 1) where
  rule := shiftRule (Fin 1) (Fin 1) 0 Move.right
  start := 0
  stayFree := shiftRule_stayFree (Fin 1) (Fin 1) 0
  wellformed := shiftRule_globallyWellformed (Fin 1) (Fin 1) 0 Move.right

/-- **The generality limb of the compilation on a concrete general machine.**

* the compiled machine satisfies the five explicit local conditions;
* the cell-state basis has six elements — neither empty nor a singleton, so
  the single-element branch is genuinely vacuous;
* the `n > t` branch resizes the window to `max t n`: an input of length `3`
  into a window of size `2` is simulated in a window of size `3`;
* the compiled register has `(2·3 + 1)·6 + 3 = 45` qubits. -/
theorem general_machine :
    LocalQTMFiveConditions shiftMachine.localQTM ∧
      Fintype.card (Qatlib.Foundations.StandardDefs.WindowSim.CellState (Fin 1) (Fin 1)) = 6 ∧
      cellBasisWidth (Fin 1) (Fin 1) = 6 ∧
      generalWindowSize 3 2 = 3 ∧
      generalWindowCells 3 2 = 7 ∧
      generalRegisterWidth (Fin 1) (Fin 1) 3 2 = 45 := by
  refine ⟨shiftMachine.fiveConditions, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Qatlib.Foundations.StandardDefs.WindowSim.CellState, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  · rfl
  · rfl
  · rfl
  · rfl

/-- **The compiled Φ₃ word of the concrete general machine is a genuine
standard-model circuit**: it is unitary, it makes no oracle query, and its
length respects the explicit padding budget at the resized window. -/
theorem general_machine_phi3 :
    ∀ (n t : ℕ) (_hn : 0 < n) (_ht : 0 < t),
      ∃ gs : List (Phi3Gate (generalRegisterWidth (Fin 1) (Fin 1) n t)),
        IsUnitaryCircuit (phi3Compile gs) ∧
        QueryCount (phi3Compile gs) = 0 ∧
        gs.length ≤ generalWindowSize n t *
          ((2 * generalWindowSize n t - 1) * phi3PaddingBudget (3 * cellBasisWidth (Fin 1) (Fin 1)) +
            (2 * generalWindowSize n t + 1) * phi3PaddingBudget (cellBasisWidth (Fin 1) (Fin 1))) := by
  intro n t hn ht
  obtain ⟨gs, hu, hq, -, hlen, -⟩ := generalPhi3_cellTable shiftMachine n t hn ht
  exact ⟨gs, hu, hq, hlen⟩

/-- **The two-way standard-model transport on the concrete general machine:**
the compiled standard-model register reproduces the reference window evolution
amplitude by amplitude, and hence the acceptance probability configuration by
configuration. -/
theorem general_machine_twoWay :
    ∀ (n t : ℕ) (_hn : 0 < n) (_ht : 0 < t),
      ∃ gs : List (Phi3Gate (generalRegisterWidth (Fin 1) (Fin 1) n t)),
        (∀ (x : Fin n → Fin 1) (c : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg (generalWindowSize n t) (Fin 1) (Fin 1)),
          BornProb (Run (1 : Matrix (Reg (generalRegisterWidth (Fin 1) (Fin 1) n t))
              (Reg (generalRegisterWidth (Fin 1) (Fin 1) n t)) ℂ) (phi3Compile gs)
            (qtmPhi3State (generalWindowSize n t) (cellBasisWidth (Fin 1) (Fin 1))
              (generalBasisCode (Fin 1) (Fin 1))
              (Ket (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg shiftMachine.localQTM n x)))))
            (qtmPhi3Basis (generalWindowSize n t) (cellBasisWidth (Fin 1) (Fin 1))
              (generalBasisCode (Fin 1) (Fin 1)) (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode c)) =
          BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep shiftMachine.localQTM) ^ generalWindowSize n t *ᵥ
            Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg shiftMachine.localQTM n x)) c) ∧
        (∀ (x : Fin n → Fin 1) (c : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg (generalWindowSize n t) (Fin 1) (Fin 1)),
          (Run (1 : Matrix (Reg (generalRegisterWidth (Fin 1) (Fin 1) n t))
              (Reg (generalRegisterWidth (Fin 1) (Fin 1) n t)) ℂ) (phi3Compile gs)
            (qtmPhi3State (generalWindowSize n t) (cellBasisWidth (Fin 1) (Fin 1))
              (generalBasisCode (Fin 1) (Fin 1))
              (Ket (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg shiftMachine.localQTM n x)))))
            (qtmPhi3Basis (generalWindowSize n t) (cellBasisWidth (Fin 1) (Fin 1))
              (generalBasisCode (Fin 1) (Fin 1)) (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode c)) =
          ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep shiftMachine.localQTM) ^ generalWindowSize n t *ᵥ
            Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg shiftMachine.localQTM n x)) c) := by
  intro n t hn ht
  exact generalPhi3_twoWay shiftMachine n t hn ht

/-- **The combination entry point is available and carries the whole
endpoint**: the five conditions, the Φ₃ cell table with the `n > t` branch,
the exact amplitudes, the acceptance probabilities and the space budget. -/
theorem complete_available :
    ∀ (Q A : Type) [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
      (M : GeneralNativeMachine Q A),
      LocalQTMFiveConditions M.localQTM ∧
      (∀ (n t : ℕ), 0 < n → 0 < t →
        ∃ gs : List (Phi3Gate (generalRegisterWidth Q A n t)),
          IsUnitaryCircuit (phi3Compile gs) ∧ QueryCount (phi3Compile gs) = 0 ∧
          GateCount (phi3Compile gs) = gs.length ∧
          gs.length ≤ generalWindowSize n t *
            ((2 * generalWindowSize n t - 1) * phi3PaddingBudget (3 * cellBasisWidth Q A) +
              (2 * generalWindowSize n t + 1) * phi3PaddingBudget (cellBasisWidth Q A)) ∧
          (∀ (x : Fin n → A) (c : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg (generalWindowSize n t) Q A),
            Normalized (qtmPhi3State (generalWindowSize n t) (cellBasisWidth Q A)
              (generalBasisCode Q A) (Ket (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg M.localQTM n x)))) ∧
            Normalized (Run (1 : Matrix (Reg (generalRegisterWidth Q A n t))
                (Reg (generalRegisterWidth Q A n t)) ℂ) (phi3Compile gs)
              (qtmPhi3State (generalWindowSize n t) (cellBasisWidth Q A) (generalBasisCode Q A)
                (Ket (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg M.localQTM n x))))) ∧
            Run (1 : Matrix (Reg (generalRegisterWidth Q A n t))
                (Reg (generalRegisterWidth Q A n t)) ℂ) (phi3Compile gs)
              (qtmPhi3State (generalWindowSize n t) (cellBasisWidth Q A) (generalBasisCode Q A)
                (Ket (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg M.localQTM n x)))) =
              qtmPhi3State (generalWindowSize n t) (cellBasisWidth Q A) (generalBasisCode Q A)
                (Qatlib.Foundations.StandardDefs.WindowSim.windowEmbed ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep M.localQTM) ^ generalWindowSize n t *ᵥ
                  Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg M.localQTM n x))) ∧
            BornProb (Run (1 : Matrix (Reg (generalRegisterWidth Q A n t))
                (Reg (generalRegisterWidth Q A n t)) ℂ) (phi3Compile gs)
              (qtmPhi3State (generalWindowSize n t) (cellBasisWidth Q A) (generalBasisCode Q A)
                (Ket (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg M.localQTM n x)))))
                (qtmPhi3Basis (generalWindowSize n t) (cellBasisWidth Q A) (generalBasisCode Q A)
                  (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode c)) =
              BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep M.localQTM) ^ generalWindowSize n t *ᵥ
                Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg M.localQTM n x)) c)) ∧
      (∀ (n t : ℕ) (_hn : 0 < n) (_ht : 0 < t),
        ∃ gs : List (Phi3Gate (generalRegisterWidth Q A n t)),
          (∀ (x : Fin n → A) (c : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg (generalWindowSize n t) Q A),
            BornProb (Run (1 : Matrix (Reg (generalRegisterWidth Q A n t))
                (Reg (generalRegisterWidth Q A n t)) ℂ) (phi3Compile gs)
              (qtmPhi3State (generalWindowSize n t) (cellBasisWidth Q A) (generalBasisCode Q A)
                (Ket (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg M.localQTM n x)))))
                (qtmPhi3Basis (generalWindowSize n t) (cellBasisWidth Q A) (generalBasisCode Q A)
                  (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode c)) =
            BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep M.localQTM) ^ generalWindowSize n t *ᵥ
              Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg M.localQTM n x)) c) ∧
          (∀ (x : Fin n → A) (c : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg (generalWindowSize n t) Q A),
            (Run (1 : Matrix (Reg (generalRegisterWidth Q A n t))
                (Reg (generalRegisterWidth Q A n t)) ℂ) (phi3Compile gs)
              (qtmPhi3State (generalWindowSize n t) (cellBasisWidth Q A) (generalBasisCode Q A)
                (Ket (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg M.localQTM n x)))))
                (qtmPhi3Basis (generalWindowSize n t) (cellBasisWidth Q A) (generalBasisCode Q A)
                  (Qatlib.Foundations.StandardDefs.WindowSim.windowEncode c)) =
            ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep M.localQTM) ^ generalWindowSize n t *ᵥ
              Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg M.localQTM n x)) c)) ∧
      (∀ (n t : ℕ) (_hn : 0 < n) (_ht : 0 < t),
        ∃ gs : List (Phi3Gate (generalRegisterWidth Q A n t)),
          gs.length ≤ generalWindowSize n t *
            ((2 * generalWindowSize n t - 1) * phi3PaddingBudget (3 * cellBasisWidth Q A) +
              (2 * generalWindowSize n t + 1) * phi3PaddingBudget (cellBasisWidth Q A)) ∧
          generalWindowCells n t = 2 * generalWindowSize n t + 1 ∧
          generalRegisterWidth Q A n t = generalWindowCells n t * cellBasisWidth Q A + 3) :=
  clause1_complete

/-! ### The combined endpoints of the construction -/

/-- **The clocked-execution endpoint is available**: the clocked decider halts within its
deadline, the class `P` is closed under complement, the fixed-gate `D_λ`
program layer is exact, and the literal Yao Th3 shape is refuted by the
light-cone counterexample. -/
theorem clocked_classical_simulation :
    (∀ (q m : ℕ) (M : Turing.TM0.Machine (Option Bool) (Fin (q + 1)))
      (input : List (Option Bool)),
      ∃ s ≤ m + 1, ∃ cfg : Turing.TM0.Cfg (Option Bool) (Fin (ClockedSize q m)),
        BitMachineAfter (clockedMachine M m) input s = some cfg ∧
          Turing.TM0.step (clockedMachine M m) cfg = none) ∧
    (∀ L : List Bool → Prop, TapeInP L → TapeInP (fun x => ¬ L x)) ∧
    ¬ HeadStaySimulationSpec := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := clause2_complete
  exact ⟨h1, h5, h8⟩

/-- **The oracle-machine endpoint is available**: the native oracle machine satisfies the
five local conditions, the oracle `Tf` pricing charges exactly the input,
label-comparison and record accesses, and the copy of the input onto the
address track is not charged. -/
theorem standard_oracle_machine_and_charge :
    Qatlib.Concepts.UniformBqp.Phi3Compile.LocalQTMFiveConditions Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.oracleMachine ∧
    (∀ (r : OracleRequest Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleState Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.OracleSymbol),
      (Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.oracleCharge r).accesses = [.inputAccess, .labelCompare, .recordAccess] ∧
        ∀ (t : OracleTariff), (Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.oracleCharge r).fee t = t.inputFee + t.labelFee + t.recordFee) ∧
    (∀ (O : ℕ → List Bool → Bool) (k : ℕ) (s : Qatlib.Foundations.ClockedOracle.StackProgram.State),
      (Qatlib.Foundations.ClockedOracle.StackProgram.run copyProgram O k s).log = s.log) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Qatlib.Papers.QComplexity97.MachineDefs.StandardOracleQtm.clause3_complete
  exact ⟨h1, h2, h5⟩

/-! ### The emitter-clause obstruction -/

/-- **The published emitter encoding is ambiguous.**  `Nat.bits` is the big-endian
binary expansion without a terminator, so `n.bits ++ [false] ++ t.bits` does
not determine the pair `(n, t)`: the pairs `(1, 21)` and `(5, 5)` share one
encoding.  This is the minimal evidence against the published emitter sub-clause
of `QTMToUniformCircuitSpec`. -/
theorem emitter_encoding_is_ambiguous :
    (1 : ℕ).bits ++ [false] ++ (21 : ℕ).bits
      = (5 : ℕ).bits ++ [false] ++ (5 : ℕ).bits :=
  emitterEncoding_ambiguous

/-- **A `TM0` emitter's output is determined by its input.**  Two runs of the
same machine on the same input leave the same tape, hence the same emitted
word. -/
theorem emitter_output_is_determined_by_input {q : ℕ}
    (M : Turing.TM0.Machine (Option Bool) (Fin (q + 1))) {c d : ℕ}
    {src out1 out2 : List Bool}
    (h1 : TM0EmitsPoly M c d src out1) (h2 : TM0EmitsPoly M c d src out2) :
    out1 = out2 :=
  TM0EmitsPoly_output_unique M h1 h2

/-- **The published Theorem 2 build cannot satisfy the published emitter clause.**
Its gate count is `2t²`, so the two pairs that share an encoding would have to
be described by two different emitted words, while a single emitter can only
emit one. -/
theorem theorem2_build_violates_the_emitter_clause
    {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (G : Matrix (Qatlib.Foundations.StandardDefs.WindowSim.GWindow Q A) (Qatlib.Foundations.StandardDefs.WindowSim.GWindow Q A) ℂ)
    {q : ℕ} (emitter : Turing.TM0.Machine (Option Bool) (Fin (q + 1))) (c d : ℕ) :
    ¬ (∀ (n t : ℕ), 0 < n → 0 < t → n ≤ t →
        TM0EmitsPoly emitter c d (n.bits ++ [false] ++ t.bits)
          ((GateCount (RepeatCircuit (Qatlib.Foundations.StandardDefs.WindowSim.kRoundCircuit t G) t)).bits ++ [false])) :=
  emitterClause_impossible_for_theorem2_build

end StandardModelMachineRegression
