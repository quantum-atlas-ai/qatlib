/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibTests.FixedGateEffectiveCoreRegression
public import Qatlib.Papers.QComplexity97.MachineModel.LocalMachineUniformDefs
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.NativeQuantumMachineDefs
public import Qatlib.Papers.QComplexity97.MachineModel.LocalMachineUniform
public import Qatlib.Concepts.LocalMachine.LocalTransport.LocalMachine
public import Qatlib.Concepts.LocalMachine.LocalTransport.LocalMachineDefs
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.FixedGateEffective
public import QatlibTests.FixedGateEffectiveRegression

@[expose] public section

open QatlibTests.FixedGateEffectiveCoreRegression
open QatlibTests.FixedGateEffectiveCoreRegression.Qatlib.FixedGateEffectiveRegression
open Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Papers.QComplexity97.MachineDefs
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QmaCompleteness.WitnessSampler Qatlib.Concepts.QmaCompleteness.WitnessSampler.SeparatingQMAFromQCMAWithAClassicalOracle2025 Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Expansion
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Simulation
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.LocalMachine.LocalTransport.LocalMachine
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.RitzPipeline

/-! v3 construction entry for Foundations-LOCAL-MACHINE.
The model, complete statements, answers and actual consumers are pending.
This import wiring supplies no mathematical completion evidence.

The `Foundations-LOCAL-MACHINE` package is wired here through its strict regression
`QatlibTests.LocalMachineUniformCostRegression`: the repaired
normal-form Fourier rule of `LocalMachineUniformNext` enters the global
closure through this unique anchor, together with the legality comparison
against the frozen printed table and the Theorem 8.8 head schedule with its
exact `2n + 4` step budget.

The `Foundations-FIXED-GATE-SYNTHESIS` package is wired here through its strict
regression `QatlibTests.FixedGateEffectiveRegression`: the new phase
bookkeeping, the eighth-root phase content of the fixed controlled-phase
table, the controlled-phase transport, and the `G1`/`G2` obligations of the
Dev fixed-gate compiler enter the global closure through this unique anchor. -/
set_option autoImplicit false


/-- The unique anchor of the `Foundations-FIXED-GATE-SYNTHESIS` strict regression: the
controlled-phase transport and the fixed-table phase content are available from the
global closure. -/
theorem infrastructure_s1_local_machine_fixed_gate_effective :
    controlledPhaseMatrix (0 : Fin 2) (1 : Fin 2) (2 * (Real.pi / 4))
        * parityPhaseMatrix (0 : Fin 2) (1 : Fin 2) (Real.pi / 4)
      = oneWirePhaseMatrix (1 : Fin 2) (Real.pi / 4)
        * oneWirePhaseMatrix (0 : Fin 2) (Real.pi / 4) :=
  QatlibTests.FixedGateEffectiveCoreRegression.Qatlib.FixedGateEffectiveRegression.controlled_phase_transport_two_wires

namespace Qatlib.LocalMachineUniformNextRegression

/-- The repaired normal-form Fourier rule of the Dev package is a locally
well-formed local rule, and it has no `stay` transition at all. -/
theorem repaired_fourier_rule_local_wellformed :
    nfRule.LocalWellformed ∧
      (∀ (q : Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState) (a : FourierSymbol) (q' : Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState) (b : FourierSymbol),
        nfRule.step q a Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay q' b = 0) :=
  ⟨Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfRule_localWellformed, fun q a q' b => Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfRule_no_stay q a q' b⟩

/-- The legality comparison demanded by the card: the printed table of the
frozen layer is *not* locally well-formed, while the repaired rule of this
package is.  The frozen refutation is the `→`/`←` interference between the
scanning state `qb` and the state `qa`; the repaired rule removes the shared
successor state instead. -/
theorem fourier_rule_legality_comparison :
    ¬ fourierRule.LocalWellformed ∧ nfRule.LocalWellformed :=
  ⟨fourierRule_not_localWellformed, Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfRule_localWellformed⟩

/-- The repaired machine spends exactly the Theorem 8.8 step budget
`2n + 4`, the same budget as the frozen `bvFourierTime`. -/
theorem repaired_fourier_budget :
    ∀ n : ℕ, Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfBudget n = bvFourierTime n := by
  intro n
  rfl

/-- The Theorem 8.8 head schedule of the repaired machine: the Hadamard scan
over the data cells, the turn-around on the blank right of them, the walk back
over the data cells, and the closing excursion that halts the head at the
start cell. -/
theorem repaired_fourier_head_schedule (n : ℕ) (hn : 1 ≤ n) :
    (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun n n).1 = Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState.scan ∧
      (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun n (2 * n)).1 = Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState.back ∧
      (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun n (2 * n + 1)).1 = Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState.back ∧
      (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun n (2 * n + 2)).1 = Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState.zig ∧
      (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun n (2 * n + 3)).1 = Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState.zin ∧
      (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun n (2 * n + 4)).1 = Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState.halt := by
  have hscan := Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun_scan n n (by omega)
  have hback := Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun_back n (2 * n) (by omega) (by omega)
  have h1 := Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun_at_2n1 n hn
  have h2 := nfCtrlRun_at_2n2 n hn
  have h3 := nfCtrlRun_at_2n3 n hn
  have h4 := Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun_halt n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hscan]
  · rw [hback]
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · show (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun n (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfBudget n)).1 = Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState.halt
    rw [h4]

/-- The halt head of the repaired machine is at the start cell, after exactly
`2n + 4` steps. -/
theorem repaired_fourier_halt_head (n : ℕ) (hn : 1 ≤ n) :
    Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun n (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfBudget n) = (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState.halt, 1) :=
  Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun_halt n hn

/-- A concrete instance of the schedule: on a three-bit input the repaired
machine scans the three data cells, walks back over them and halts at the
start cell after ten steps. -/
theorem repaired_fourier_instance_three_bits :
    Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun 3 3 = (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState.scan, 1 + 3) ∧
      Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun 3 6 = (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState.back, 2 * 3 + 1 - 6) ∧
      Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun 3 (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfBudget 3) = (Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.NFState.halt, 1) := by
  have hscan := Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun_scan 3 3 (by omega)
  have hback := Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun_back 3 6 (by omega) (by omega)
  have hhalt := Qatlib.Papers.QComplexity97.MachineDefs.LocalMachineUniform.nfCtrlRun_halt 3 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hscan]
  · rw [hback]
  · rw [hhalt]

end LocalMachineUniformNextRegression
end Qatlib
