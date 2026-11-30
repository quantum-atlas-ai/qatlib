/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.PauliClifford.PauliAlgebra.CliffordStabilizerCoreDefs
public import Qatlib.Concepts.CliffordTheory.TableauSim
public meta import Mathlib.Data.ZMod.Defs
public meta import Qatlib.Concepts.CliffordTheory.TableauSim

@[expose] public section

open Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank  Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.StabilizerDesign
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CliffordTheory.TableauSim
open Qatlib.Concepts.CliffordTheory.TableauSim.BitExecution
open Qatlib.Concepts.CliffordTheory.TableauSim.BitExecution.BitExpr
open Qatlib.Concepts.CliffordTheory.TableauSim.Program

/-! # Strict consumer of tableau measured-feedback execution

The same program first applies H, then measures Z at random, and finally applies the deterministic Z feedback according to the actual recorded outcome.
The physical joint masses of the two fair-bit paths are checked separately; the legacy cost fields and the newly added actual bit program are consumed separately.
-/

set_option autoImplicit false

namespace QatlibTests.TableauMeasuredRunRegression

open Matrix

/-- The one-qubit canonical zero tableau. -/
def zero1 : Tableau 1 1 := zeroTableau 1

/-- One-qubit X/Z observables. -/
def X1 : PauliElem 1 := ⟨fun _ => .X, 0⟩
def Z1 : PauliElem 1 := ⟨fun _ => .Z, 0⟩

/-- After H, measure Z at random; the two branches each apply the deterministic feedback for the corresponding sign. -/
def demoProgram : Program 1 1 :=
  .gate (.H 0) (.random 0 Z1
    (.deterministic Z1 false .halt)
    (.deterministic Z1 true .halt))

/-- After the random measurement the only generator is Z signed by the outcome, so the deterministic feedback consumes no fair bit. -/
theorem measured_z_member (b : Bool) :
    signedMeasuredPauli Z1 b ∈ generatedSubgroup (tableauGenerators
      (measuredTableau (update (.H 0) zero1) 0 Z1 b)) := by
  rw [show tableauGenerators (measuredTableau (update (.H 0) zero1) 0 Z1 b) =
    [signedMeasuredPauli Z1 b] by cases b <;> decide +kernel]
  exact self_mem_cons _ []

/-- The demo program's gate, the random anticommutation, and its two deterministic branches all satisfy validity. -/
theorem demoProgram_valid : Program.Valid zero1 demoProgram := by
  refine ⟨by simp [legalGate], ?_⟩
  refine ⟨by decide, ?_, ?_, ?_⟩
  · unfold pauliAnticommutes symplecticVec
    decide +kernel
  · exact ⟨by decide, measured_z_member false, trivial⟩
  · exact ⟨by decide, measured_z_member true, trivial⟩

/-- The consistency of the canonical zero tableau is reused directly from the verified base. -/
theorem zero1_consistent : ConsistentTableau zero1 :=
  Qatlib.Concepts.PauliClifford.PauliAlgebra.zero_tableau_consistent 1

/-- The actual zero ket belongs to the code space of the canonical zero tableau. -/
theorem ketZero_mem : Ket (ZeroStr 1) ∈ codeSpace zero1 := by
  apply (mem_zero_code_iff 1 _).mpr
  exact ⟨1, (one_smul ℂ _).symm⟩

/-- The true path has joint Born mass `1/2`, consumes exactly one fair bit, and its final state remains in the output code. -/
theorem demo_true_physical :
    ∃ result, physicalExecute demoProgram (initial zero1 [true]) (Ket (ZeroStr 1)) = some result ∧
      result.jointMass = 1 / 2 ∧ result.machine.fairBits = 1 ∧
      Normalized result.state ∧ result.state ∈ codeSpace result.machine.tableau := by
  obtain ⟨result, hr, hstate, _hcons, hjoint, hfair, _htime, _hspace⟩ :=
    exists_physical_execution_of_valid_tableau_program demoProgram zero1 [true] (Ket (ZeroStr 1)) (by decide) demoProgram_valid
      zero1_consistent (normalized_ket _) ketZero_mem (by decide)
  refine ⟨result, hr, ?_, ?_, hstate⟩
  · simpa [Program.consumedFairBits, demoProgram] using hjoint
  · simpa [Program.consumedFairBits, demoProgram] using hfair

/-- The false path has the same fair-bit mass and exact consumption, but takes the negative-sign deterministic feedback. -/
theorem demo_false_physical :
    ∃ result, physicalExecute demoProgram (initial zero1 [false]) (Ket (ZeroStr 1)) = some result ∧
      result.jointMass = 1 / 2 ∧ result.machine.fairBits = 1 ∧
      Normalized result.state ∧ result.state ∈ codeSpace result.machine.tableau := by
  obtain ⟨result, hr, hstate, _hcons, hjoint, hfair, _htime, _hspace⟩ :=
    exists_physical_execution_of_valid_tableau_program demoProgram zero1 [false] (Ket (ZeroStr 1)) (by decide) demoProgram_valid
      zero1_consistent (normalized_ket _) ketZero_mem (by decide)
  refine ⟨result, hr, ?_, ?_, hstate⟩
  · simpa [Program.consumedFairBits, demoProgram] using hjoint
  · simpa [Program.consumedFairBits, demoProgram] using hfair

/-- The legacy mathematical cost fields on the true path: one fair bit, symbolic clock 20, symbolic space 14, and two records. -/
theorem demo_true_machine_fields :
    (execute demoProgram (initial zero1 [true])).map
      (fun r => (r.tape, r.outcomes, r.fairBits, r.elapsed, r.peakSpace)) =
    some ([], [true, true], 1, 20, 14) := by
  decide +kernel

/-- The false path likewise consumes only one fair bit; the deterministic feedback consumes no additional fair bit. -/
theorem demo_false_machine_fields :
    (execute demoProgram (initial zero1 [false])).map
      (fun r => (r.tape, r.outcomes, r.fairBits, r.elapsed, r.peakSpace)) =
    some ([], [false, false], 1, 20, 14) := by
  decide +kernel

/-- The final finite-bit row on the true path is `+Z`. -/
theorem demo_true_final_row :
    (execute demoProgram (initial zero1 [true])).map (fun r => r.tableau 0) =
      some (encode Z1) := by
  decide +kernel

/-- The final finite-bit row on the false path is the negatively signed `-Z`. -/
theorem demo_false_final_row :
    (execute demoProgram (initial zero1 [false])).map (fun r => r.tableau 0) =
      some (encode (signedMeasuredPauli Z1 false)) := by
  decide +kernel

/-- A random step on an empty tape must fail; a measurement outcome cannot be produced for free. -/
theorem empty_tape_refused :
    execute (.random 0 Z1 .halt .halt) (initial zero1 []) = none := rfl

/-- The tableau serialization length and the space account use the same actual bit count. -/
example (s : Machine 1 1) : (tableauBits s.tableau).length = 4 := by
  rw [machine_tableauBits_length]
  decide

/-- The physical transport interface of the S gate is directly consumable on general inputs. -/
example (s : Machine 1 1) (ψ : QState (Reg 1)) (hn : Normalized ψ)
    (hψ : ψ ∈ codeSpace s.tableau) :
    Normalized (Uword [.S 0] *ᵥ ψ) ∧ Uword [.S 0] *ᵥ ψ ∈ codeSpace (gateStep s (.S 0)).tableau :=
  gateStep_state s (.S 0) (by simp [legalGate]) ψ hn hψ

/-- The physical transport interface of CNOT is directly consumable on general two-qubit inputs. -/
example (s : Machine 2 2) (ψ : QState (Reg 2)) (hn : Normalized ψ)
    (hψ : ψ ∈ codeSpace s.tableau) :
    Normalized (Uword [.CNOT 0 1] *ᵥ ψ) ∧
      Uword [.CNOT 0 1] *ᵥ ψ ∈ codeSpace (gateStep s (.CNOT 0 1)).tableau :=
  gateStep_state s (.CNOT 0 1) (by simp [legalGate]) ψ hn hψ

end QatlibTests.TableauMeasuredRunRegression

namespace Qatlib.CertifiedStage.TableauMeasuredRun.BitExecution.Regression

/-! A direct consumer of the bit-action foundation; it does not claim that tableau compilation or whole-run charging is complete. -/

private def miniFrame : BitFrame 2 :=
  { input := [true, false, true], regs := ⟨#[false, false], rfl⟩, output := [] }

private def miniCode : List (BitInstr 2) :=
  [.assign 0 (.bxor (.input 0) (.input 1)),
    .assign 1 (.band (.reg 0) (.input 2)),
    .emit (.bnot (.reg 1)), .emit (.bxor (.reg 0) (.reg 1))]

#guard scanBit miniFrame.input 0
#guard !(scanBit miniFrame.input 1)
#guard scanBit miniFrame.input 2
#guard !(scanBit miniFrame.input 5)
#guard (scanTrace (R := 2) miniFrame.input 2).length == 5
#guard (scanTrace (R := 2) miniFrame.input 5).length == 11
#guard (bitRun miniCode miniFrame).output == [false, false]
#guard bankRead (bitRun miniCode miniFrame).regs 0
#guard bankRead (bitRun miniCode miniFrame).regs 1
#guard (bitRunTrace miniCode miniFrame).length == 23

example : BlockExec miniCode miniFrame (bitRunTrace miniCode miniFrame) (bitRun miniCode miniFrame) :=
  bitRun_exec _ _

example : (bitRun miniCode miniFrame).input = miniFrame.input := bitRun_input _ _

example : (bitRun miniCode miniFrame).output.length =
    miniFrame.output.length + (miniCode.filter BitInstr.isEmit).length := bitRun_output_length _ _

/-- Every input read node includes the actual scan cost, and the static bound is verified from the actual code syntax. -/
example : (bitRunTrace miniCode miniFrame).length ≤ 92 := by
  have hn : ∀ i ∈ miniCode, i.expr.nodes ≤ 3 := by
    intro i hi
    simp only [miniCode, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  have ha : ∀ i ∈ miniCode, i.expr.maxRead ≤ 2 := by
    intro i hi
    simp only [miniCode, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  simpa [miniCode] using bitRun_bound miniCode miniFrame 3 2 hn ha


private def phaseFrame : BitFrame 8 :=
  { input := [], regs := ⟨#[true, true, true, false, false, false, false, false], rfl⟩, output := [] }

-- The 3+1 overflow wraps back to 0, testing genuine register reads and writes.
#guard !(bankRead (bitRun phaseAddCode phaseFrame).regs 0)
#guard !(bankRead (bitRun phaseAddCode phaseFrame).regs 1)
#guard (bitRunTrace phaseAddCode phaseFrame).length == 16

example : bankRead (bitRun phaseAddCode phaseFrame).regs 0 = ((3 : ZMod 4) + 1).val.testBit 0 ∧
    bankRead (bitRun phaseAddCode phaseFrame).regs 1 = ((3 : ZMod 4) + 1).val.testBit 1 :=
  phaseAdd_correct phaseFrame 3 1 rfl rfl rfl rfl

example : (bitRunTrace phaseAddCode phaseFrame).length = 16 := phaseAdd_trace_length _



private def testBank (b : Bool) : BitBank 8 := ⟨#[false,false,false,false,false,false,false,b], rfl⟩

private def gateFrame : BitFrame 8 :=
  ⟨tableauBits (zeroTableau 2), testBank false, []⟩

#guard (bitRun (gateTableauCode (n := 2) (m := 2) (.H 0)) gateFrame).output ==
  [true,false,false,false,false,false, false,false,false,true,false,false]

example (n m : ℕ) (t : Tableau n m) (g : CliffordGate n) (f : BitFrame 8)
    (hf : f.input = tableauBits t) :
    (bitRun (gateTableauCode (m := m) g) f).output = tableauBits (update g t) ++ f.output :=
  gateTableauCode_correct g t f hf

private def cnotRow : Row 2 := ⟨![true,false], ![false,true], 0⟩
private def cnotFrame : BitFrame 8 := ⟨tableauBits (fun _ : Fin 1 => cnotRow), testBank false, []⟩

-- CNOT's phase correction must not be omitted; the output is the negatively signed YY.
#guard (bitRun (gateTableauCode (n := 2) (m := 1) (.CNOT 0 1)) cnotFrame).output ==
  [true,true,true,true,false,true]

private def mulR : Row 1 := ⟨fun _ => true, fun _ => false, 1⟩
private def mulS : Row 1 := ⟨fun _ => false, fun _ => true, 2⟩
private def mulFrame : BitFrame 8 := ⟨mulR.bits ++ mulS.bits, testBank true, []⟩

-- The phases give 1+2+3 = 2 mod 4; the check is not limited to the cocycle-free commuting product.
#guard (bitRun (mulRowCode (rowLayout 1 0) (rowLayout 1 4)) mulFrame).output ==
  [true,true,false,true]

private def duplicateZ : Tableau 1 2 := fun _ => zeroTableau 1 0
private def measuredX : PauliElem 1 := ⟨fun _ => .X, 0⟩
private def measureFrame (b : Bool) : BitFrame 8 :=
  ⟨tableauBits duplicateZ ++ (encode measuredX).bits, testBank b, []⟩

-- The second row anticommutes with X, so the reference Z row must actually be multiplied in, giving I; the two outcome records carry opposite pivot signs.
#guard (bitRun (measuredTableauCode (n := 1) (m := 2) 0) (measureFrame true)).output ==
  [true,false,false,false, false,false,false,false]
#guard (bitRun (measuredTableauCode (n := 1) (m := 2) 0) (measureFrame false)).output ==
  [true,false,false,true, false,false,false,false]

example (n m : ℕ) (t : Tableau n m) (a : Fin m) (p : PauliElem n) (b : Bool)
    (f : BitFrame 8) (hf : f.input = tableauBits t ++ (encode p).bits)
    (hb : bankRead f.regs 7 = b) :
    (bitRun (measuredTableauCode (n := n) a) f).output = tableauBits (measuredTableau t a p b) ++ f.output := by
  simpa only [measureTableau_eq] using measuredTableauCode_correct a t p b f hf hb

example (n m : ℕ) (t : Tableau n m) (a : Fin m) (p : PauliElem n) (b : Bool)
    (f : BitFrame 8) (hf : f.input = tableauBits t ++ (encode p).bits)
    (hb : bankRead f.regs 7 = b) (ψ : QState (Reg n))
    (ht : ConsistentTableau t) (hp : IsHermitianPauli p) (ha : pauliAnticommutes (t a).decode p)
    (hn : Normalized ψ) (hψ : ψ ∈ codeSpace t) :
    (bitRun (measuredTableauCode (n := n) a) f).output = tableauBits (measuredTableau t a p b) ++ f.output ∧
    Normalized (branchState p b ψ) ∧ branchState p b ψ ∈ codeSpace (measuredTableau t a p b) := by
  have hbyte := measuredTableauCode_correct a t p b f hf hb
  have hbranch := randomStep_branchState (initial t []) a p hp ha b [] ψ hn hψ ht
  exact ⟨by simpa only [measureTableau_eq] using hbyte, by simpa only [randomStep_tableau, initial] using hbranch⟩

-- This cost is obtained by an independent bit-by-bit scan and Boolean circuit counting; the two data branches use the same circuit.
#guard (bitRunTrace (measuredTableauCode (n := 1) (m := 2) 0) (measureFrame true)).length == 455
#guard (bitRunTrace (measuredTableauCode (n := 1) (m := 2) 0) (measureFrame false)).length == 455
#guard prepareInput [true,false] [false,true] (testBank false) == [true,false,false,true]
#guard (prepareTrace [true,false] [false,true] (testBank false)).length == 18

example (n m : ℕ) (a : Fin m) (f : BitFrame 8) :
    (bitRunTrace (measuredTableauCode (n := n) a) f).length ≤
      m * (9 * n + 11) * ((2 * ((m + 1) * rowWidth n) + 3) * 40 + 2) :=
  measuredTableauCode_time a f

example (table operand : List Bool) (regs : BitBank 8) :
    prepareInput table operand regs = table ++ operand := prepareInput_correct _ _ _


open QatlibTests.TableauMeasuredRunRegression

private def rawDemo (b : Bool) : Option RawResult :=
  rawRun (encodeProgram demoProgram) (rawInitial (tableauBits zero1) [b,true,false])

#guard (rawDemo true).map (fun r => r.state.bits) == some [false,true,false,false]
#guard (rawDemo false).map (fun r => r.state.bits) == some [false,true,false,true]
#guard (rawDemo true).map (fun r => r.state.tape) == some [true,false]
#guard (rawDemo false).map (fun r => r.state.tape) == some [true,false]
#guard (rawDemo true).map (fun r => r.state.outcomes) == some [true,true]
#guard (rawDemo false).map (fun r => r.state.outcomes) == some [false,false]
#guard (rawDemo true).map (fun r => fairReads r.trace) == some 1
#guard (rawDemo false).map (fun r => fairReads r.trace) == some 1
#guard (rawDemo true).map (fun r => r.trace.length) == some 155
#guard (rawDemo false).map (fun r => r.trace.length) == some 155
#guard (rawRun (encodeProgram demoProgram) (rawInitial (tableauBits zero1) [])).isNone
#guard (rawRun (RawProgram.halt : RawProgram 0 0) (rawInitial [] [])).map (fun r => r.trace.length) == some 1

example (n m : ℕ) (p : RawProgram n m) (s : RawState) (rr : RawResult)
    (hr : rawRun p s = some rr) : fairReads rr.trace + rr.state.tape.length = s.tape.length :=
  rawRun_tape_conservation p s rr hr

/-- The raw output, the physical Born mass, and the actual charging all belong to the same whole run. -/
example (b : Bool) :
    ∃ rr pr, rawRun (encodeProgram demoProgram) (rawInitial (tableauBits zero1) [b]) = some rr ∧
      physicalExecute demoProgram (initial zero1 [b]) (Ket (ZeroStr 1)) = some pr ∧
      RepresentsMachine rr.state pr.machine ∧ Normalized pr.state ∧
      pr.state ∈ codeSpace pr.machine.tableau ∧ pr.jointMass = (1 / 2 : ℝ) ^ fairReads rr.trace ∧
      fairReads rr.trace + rr.state.tape.length = 1 ∧
      rr.trace.length ≤ 1 + demoProgram.maxSteps * rawStepBound 1 1 := by
  exact rawPhysicalTime demoProgram zero1 [b] (Ket (ZeroStr 1)) (by decide)
    demoProgram_valid zero1_consistent (normalized_ket _) ketZero_mem (by change 1 ≤ 1; omega)

example (R : ℕ) (code : List (BitInstr R)) (f : BitFrame R) (stack : List Bool) :
    CellExec (cellOfFrame f stack) (bitRunTrace code f) (cellOfFrame (bitRun code f) stack) :=
  bitRunTrace_cellExec code f stack

private def miniCell : CellConfig 2 := cellOfFrame miniFrame []

#guard (bitRunTrace miniCode miniFrame).take 3 == [.readInput true, .right, .readInput false]

/-- When the second input bit is read, the first operand still genuinely resides on the temporary stack. -/
example : CellExec miniCell [.readInput true, .right, .readInput false]
    { miniCell with head := 1, stack := [false,true] } :=
  .cons (.read _) (.cons (.right _) (.cons (.read _) (.nil _)))

example : cellSpace { miniCell with head := 1, stack := [false,true] } = 5 := rfl

example (pre suf : List (BitAction 2)) (htr : bitRunTrace miniCode miniFrame = pre ++ suf)
    (g : CellConfig 2) (hg : CellExec miniCell pre g) : cellSpace g ≤ 25 := by
  have h := bitRun_all_prefix_space miniCode miniFrame [] pre suf htr g hg
  change cellSpace g ≤ 2 + 0 + 0 + (bitRunTrace miniCode miniFrame).length at h
  have hlen : (bitRunTrace miniCode miniFrame).length = 23 := by decide
  omega


/-- The whole run carries a genuine cell-by-cell execution witness; the random-bit stack bottom, the copying, and the feedback are all covered by the space quantifier. -/
example (b : Bool) :
    ∃ rr pr operand,
      rawRun (encodeProgram demoProgram) (rawInitial (tableauBits zero1) [b]) = some rr ∧
      physicalExecute demoProgram (initial zero1 [b]) (Ket (ZeroStr 1)) = some pr ∧
      pr.jointMass = (1 / 2 : ℝ) ^ fairReads rr.trace ∧
      LiveExec (liveOfRaw (encodeProgram demoProgram) (rawInitial (tableauBits zero1) [b]) []) rr.trace
        (liveOfRaw .halt rr.state operand) ∧
      ∀ pre suf cfg, rr.trace = pre ++ suf →
        LiveExec (liveOfRaw (encodeProgram demoProgram) (rawInitial (tableauBits zero1) [b]) []) pre cfg →
        liveBitSpace cfg ≤ 13 + demoProgram.maxSteps * rawStepBound 1 1 := by
  obtain ⟨rr, pr, operand, hr, hp, _hrep, _hnorm, _hcode, hmass, _hfair, _htime, hframes, hspace⟩ :=
    rawFrontier demoProgram zero1 [b] (Ket (ZeroStr 1)) (by decide) demoProgram_valid
      zero1_consistent (normalized_ket _) ketZero_mem (by change 1 ≤ 1; omega)
  exact ⟨rr, pr, operand, hr, hp, hmass, hframes, hspace⟩

example (n m : ℕ) (p : RawProgram n m) (s : RawState) (rr : RawResult)
    (hr : rawRun p s = some rr) :
    ∃ operand, LiveExec (liveOfRaw p s []) rr.trace (liveOfRaw .halt rr.state operand) :=
  rawRun_liveExec p s rr [] hr

/-- An empty fair-bit tape also cannot produce readFair in the operational semantics, rather than merely returning none at the outer layer. -/
example (f : LiveConfig 1 1) (ht : f.tape = []) : ¬ ∃ g, LiveStep f (.readFair true) g := by
  rintro ⟨g, h⟩
  cases h
  simp at ht

end Qatlib.CertifiedStage.TableauMeasuredRun.BitExecution.Regression
