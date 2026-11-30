/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Foundations.StandardDefs.WindowSim.QtmSimulationDefs
public import Qatlib.Concepts.UniformBqp.Phi3Compile.NativeModelFixedGate

@[expose] public section

open Qatlib.Foundations.StandardDefs.WindowSim

namespace QatlibTests.StandardModelMachineCoreRegression
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Foundations.ClockedOracle.StackProgram
open Qatlib.Concepts.UniformBqp.Phi3Compile.BoolFormula
open Qatlib.Concepts.UniformBqp.Phi3Compile.OracleTariff
open Qatlib.Concepts.QspSimulation.Achievability.HasRealParity
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.Rule
open Qatlib.Concepts.QueryComplexity.DegreeMethod.Tape
open Qatlib.Concepts.QueryComplexity.DegreeMethod.WindowConfig
open Qatlib.Concepts.UniformBqp.Phi3Compile.AddrWord

/-! Regression checks for the fixed-gate native machine construction.

This regression consumes the fixed-gate construction of the native machine address
routing and of the guarded mode flip:

* `NativeModelFixedGateModel` expands a basis-address transposition of the head address
  register into an explicit word of controlled-X gates, with the gate count of the word.
* `NativeModelFixedGate` binds that expansion to the baseline address words of
  `QAtlaslib.Concepts.QueryComplexity.DegreeMethod.NativeMachineCompletion`, proves the illegal-address and the
  spectator semantics on complete window states, and identifies the complete source
  step with the baseline identity `binaryStepWordMatrix_eq`.

The checks below instantiate the construction at concrete parameters: the address
register of the native machine window at `B = 1` is three qubits wide, the binary head
address code `110` is outside the legal range of `B = 1`, and the window is taken
without control register and without tape. -/
set_option autoImplicit false

namespace Qatlib.NativeModelFixedGateTest
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.DegreeMethod.NativeMachineCompletion
open Qatlib.Concepts.UniformBqp.Phi3Compile
open scoped BigOperators Classical Matrix ComplexConjugate

/-! ## The elementary gate word of a basis-address transposition -/

/-- The three-qubit address register of the native machine window at `B = 1`. -/
abbrev Addr3 := Qatlib.Foundations.PureStateMath.Reg 3

/-- The all-zero address register. -/
def zero3 : Addr3 := fun _ => false

/-- The address register with a single one at the given qubit. -/
def unit3 (i : Fin 3) : Addr3 := fun j => decide (j = i)

/-- Two address basis states differing in exactly one qubit need a single controlled-X
gate. -/
example : (transpositionWord zero3 (unit3 0)).length = 1 := by
  rfl

example : (transpositionWord zero3 (unit3 2)).length = 1 := by
  rfl

/-- The word exchanges the two address basis states. -/
example : AddrWord.eval (transpositionWord zero3 (unit3 0)) zero3 = unit3 0 := by
  decide

example : AddrWord.eval (transpositionWord zero3 (unit3 0)) (unit3 0) = zero3 := by
  decide

/-- Every other address basis state is fixed. -/
example : AddrWord.eval (transpositionWord zero3 (unit3 0)) (unit3 1) = unit3 1 := by
  decide

example : AddrWord.eval (transpositionWord zero3 (unit3 0)) (unit3 2) = unit3 2 := by
  decide

/-- The gate count of the word is bounded by the address register width. -/
example : (transpositionWord zero3 (unit3 0)).length ≤ 2 * 3 - 1 := by
  exact transpositionWord_length_le zero3 (unit3 0) (by decide)

/-! ## The fixed-gate words of the baseline routing and mode flip -/

/-- The legal binary head address code `100` of the window at `B = 1`. -/
def legalAddr1 : Qatlib.Foundations.PureStateMath.Reg (headQubits 1) := fun i => decide (i.val = 0)

/-- The illegal binary head address code `110` of the window at `B = 1`. -/
def illegalAddr1 : Qatlib.Foundations.PureStateMath.Reg (headQubits 1) := fun i => decide (i.val ≠ 2)

/-- The code `110` is outside the legal range of `B = 1`. -/
example : headFromBits 1 illegalAddr1 = none := by
  decide

/-- The code `000` is inside the legal range of `B = 1`. -/
example : headFromBits 1 legalAddr1 = some (false, 2) := by
  decide

/-- The fixed-gate word of the whole-address routing of the only cell of `B = 1` is a
concrete, nonempty word of controlled-X gates. -/
example : 0 < (routeGateWord 1 (windowCenterAt 1 0)).length := by
  decide

/-- The gate count of the fixed-gate routing word is bounded by the address register
width. -/
example : (routeGateWord 1 (windowCenterAt 1 0)).length ≤ 4 * (2 * headQubits 1) := by
  exact routeGateWord_length_bound 1 (windowCenterAt 1 0)

/-- The gate count of the fixed-gate mode flip word is bounded by the address register
width. -/
example : (flipGateWord 1).length ≤ (2 * 1 + 1) * (2 * headQubits 1) := by
  exact flipGateWord_length_bound 1

/-- The fixed-gate routing word fixes the illegal head address on complete
address-register states. -/
example : AddrWord.eval (routeGateWord 1 (windowCenterAt 1 0)) illegalAddr1
    = illegalAddr1 := by
  exact routeGateWord_illegal 1 (windowCenterAt 1 0) _ (by decide)

/-- The fixed-gate mode flip word fixes the illegal head address on complete
address-register states. -/
example : AddrWord.eval (flipGateWord 1) illegalAddr1 = illegalAddr1 := by
  exact flipGateWord_illegal 1 _ (by decide)

/-! ## The same words on the complete binary window -/

/-- The spectators of a window without control register and without tape. -/
def spec0 : WindowSpectators 0 0 1 := (fun _ => false, fun _ => (fun _ => false))

/-- The fixed-gate routing word is the baseline routing operation of the already
constructed window interpreter. -/
example : binaryRouteGateMatrix 0 0 1 (windowCenterAt 1 0)
    = binaryHeadRouteWordMatrix 0 0 1 (windowCenterAt 1 0) := by
  exact binaryRouteGateMatrix_eq 0 0 1 (windowCenterAt 1 0)

/-- The fixed-gate mode flip word is the baseline guarded mode flip operation of the
already constructed window interpreter. -/
example : binaryFlipGateMatrix 0 0 1 = binaryWindowFlipWordMatrix 0 0 1 := by
  exact binaryFlipGateMatrix_eq 0 0 1

/-- The control register and every tape cell are spectators of the routing word. -/
example : binaryRouteGateMatrix 0 0 1 (windowCenterAt 1 0) *ᵥ
      Pi.single (legalAddr1, spec0) 1
    = Pi.single (AddrWord.eval (routeGateWord 1 (windowCenterAt 1 0)) legalAddr1, spec0) 1 := by
  exact binaryRouteGateMatrix_spectators 0 0 1 (windowCenterAt 1 0) _ _

/-- An illegal binary head address is fixed by the routing word on complete window
states. -/
example : binaryRouteGateMatrix 0 0 1 (windowCenterAt 1 0) *ᵥ
      Pi.single (illegalAddr1, spec0) 1 = Pi.single (illegalAddr1, spec0) 1 := by
  exact binaryRouteGateMatrix_illegal 0 0 1 (windowCenterAt 1 0) _ _ (by decide)

/-- An illegal binary head address is fixed by the guarded mode flip word on complete
window states. -/
example : binaryFlipGateMatrix 0 0 1 *ᵥ Pi.single (illegalAddr1, spec0) 1
    = Pi.single (illegalAddr1, spec0) 1 := by
  exact binaryFlipGateMatrix_illegal 0 0 1 _ _ (by decide)

/-! ## The complete source step -/

/-- The complete source step on the binary window is the fixed-gate guarded mode flip
followed by the fixed-gate routing of the swept cells. -/
example {q a B : ℕ} (R : Rule (Fin q) (Fin a)) :
    R.binaryWordMatrix (windowStepOps B)
      = binaryFlipGateMatrix q a B
        * R.binaryWordMatrix ((windowCenters B).map WindowOp.cell) := by
  exact binaryStepWordMatrix_eq_gateWord R

/-- The swept-cell part of the source step is the product of the fixed-gate routing of
every swept cell around the continuous source cell table. -/
example {q a B : ℕ} (R : Rule (Fin q) (Fin a)) :
    R.binaryWordMatrix ((windowCenters B).map WindowOp.cell)
      = MatrixList.prod ((windowCenters B).map (fun i =>
          (binaryRouteGateMatrix q a B i).conjTranspose * R.binaryCanonicalGate i
            * binaryRouteGateMatrix q a B i)) := by
  exact binaryStepCells_eq_gateWord R

/-! ## The five LocalQTM conditions of the compiled native machine

The native machine model `QAtlaslib.NativeQuantumMachine.Rule` and Yao's
`LocalQTM` are compiled into each other by `toLocalQTM`; the checks below
instantiate the compilation at concrete parameters.

The native rule used here is the shift rule: it moves the head right on every
step, writes the blank symbol and keeps the state.  Its stay entries vanish,
so it is `stayFree`, and it is globally well-formed. -/

/-- The shift rule of the native machine model, at one control state and a
Boolean tape. -/
noncomputable def nativeShift : Rule (Fin 2) Bool := shiftRule (Fin 2) Bool false Move.right

/-- The stay-free property of the shift rule. -/
example : stayFree nativeShift := by
  intro q a q' b
  simp [nativeShift, shiftRule]

/-- The shift rule is globally well-formed. -/
example : nativeShift.GloballyWellformed :=
  shiftRule_globallyWellformed (Fin 2) Bool false Move.right

/-- The compiled native machine satisfies the five explicit LocalQTM
conditions. -/
example : LocalQTMFiveConditions (toLocalQTM nativeShift (0 : Fin 2) (by
    intro q a q' b; simp [nativeShift, shiftRule])
    (shiftRule_globallyWellformed (Fin 2) Bool false Move.right)) := by
  exact toLocalQTM_fiveConditions nativeShift (0 : Fin 2) (by
    intro q a q' b; simp [nativeShift, shiftRule])
    (shiftRule_globallyWellformed (Fin 2) Bool false Move.right)

/-! ## The adjacent-head boundary of the compilation

The native global unitarity delivers the sum of the two adjacent interference
terms; the check below records that content at concrete parameters. -/

/-- The combined adjacent-head constraint of the compiled shift rule. -/
example : (∑ q' : Fin 2, (star (qtmStep nativeShift (0 : Fin 2) false Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.right q' false)
      * qtmStep nativeShift (0 : Fin 2) false Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay q' false
    + star (qtmStep nativeShift (0 : Fin 2) false Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay q' false)
      * qtmStep nativeShift (0 : Fin 2) false Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.left q' false)) = 0 := by
  exact qtm_adjacent_combined_of_global nativeShift
    (shiftRule_globallyWellformed (Fin 2) Bool false Move.right)
    (0 : Fin 2) (0 : Fin 2) false false false false

/-! ## The fixed verifiable oracle slot and its tariff

The oracle slot is checked at a concrete machine: the compiled native machine
with the single query state `0` and the Boolean complement as the answer. -/

/-- The oracle slot built from the compiled native machine. -/
noncomputable def oracleSlot : OracleQTM (Fin 2) Bool :=
  toOracleQTM (toLocalQTM nativeShift (0 : Fin 2) (by
      intro q a q' b; simp [nativeShift, shiftRule])
    (shiftRule_globallyWellformed (Fin 2) Bool false Move.right)) (0 : Fin 2) (fun b => !b)

/-- The oracle slot has exactly one query state. -/
example : oracleSlot.queryStates.card = 1 := by
  simp [oracleSlot, toOracleQTM]

/-- At the query state the oracle row is the deterministic answer row. -/
example : oracleDelta oracleSlot (0 : Fin 2) false Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay (0 : Fin 2) true = 1 := by
  simp [oracleSlot, toOracleQTM, oracleDelta]

/-- Outside the query state the oracle machine agrees with the base machine. -/
example (d : Qatlib.Foundations.StandardDefs.WindowSim.QtmMove) (q' : Fin 2) (b : Bool) :
    oracleDelta oracleSlot (1 : Fin 2) false d q' b
      = (toLocalQTM nativeShift (0 : Fin 2) (by
          intro q a q' b; simp [nativeShift, shiftRule])
        (shiftRule_globallyWellformed (Fin 2) Bool false Move.right)).step
          (1 : Fin 2) false d q' b := by
  exact toOracleQTM_nonQuery_eq _ _ _ _ _ (by decide) d q' b

/-- The tariff of the oracle slot charges the three accesses. -/
example : (OracleTariff.total ⟨1, 2, 3⟩ : ℝ) = 6 := by
  norm_num [OracleTariff.total]

/-- The bill of the oracle slot is the charged query mass times the total fee. -/
example {w m steps : ℕ} (x : Fin m → Bool) (t : OracleTariff) :
    oracleSlotBill (w := w) oracleSlot m steps x t
      = oracleQueryMass (w := w) oracleSlot m steps x * t.total := by
  rfl

/-- The oracle request of a window configuration carries the head cell as
address, the control state as label and the tape symbol as record. -/
example (c : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg 1 (Fin 2) Bool) :
    (windowOracleRequest c).address = (c.head : ℕ) /\
      (windowOracleRequest c).label = c.state /\
      (windowOracleRequest c).record = c.tape c.head := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## The effective amplitude of the fixed-gate words

The fixed-gate word of a basis-address transposition realises its classical
permutation with exact amplitudes: the effective amplitude is the indicator of
the realised permutation, and the matrix entry of the word is that effective
amplitude. -/

/-- The effective amplitude of the elementary word of a basis-address
transposition is `1` exactly on the realised permutation. -/
example : AddrWord.amp (transpositionWord zero3 (unit3 0)) zero3 (unit3 0) = 1 := by
  have h : AddrWord.eval (transpositionWord zero3 (unit3 0)) zero3 = unit3 0 := by decide
  simp [AddrWord.amp, h]

/-- The effective amplitude vanishes off the realised permutation. -/
example : AddrWord.amp (transpositionWord zero3 (unit3 0)) zero3 (unit3 1) = 0 := by
  have h : AddrWord.eval (transpositionWord zero3 (unit3 0)) zero3 ≠ unit3 1 := by decide
  simp [AddrWord.amp, h]

/-- The effective amplitude of a fixed-gate word is `0` or `1`: the word
carries no amplitude error. -/
example : AddrWord.amp (transpositionWord zero3 (unit3 0)) zero3 (unit3 2) = 0
    ∨ AddrWord.amp (transpositionWord zero3 (unit3 0)) zero3 (unit3 2) = 1 :=
  AddrWord.amp_zero_or_one _ _ _

/-- The matrix entry of a fixed-gate word is its effective amplitude. -/
example : AddrWord.matrix (transpositionWord zero3 (unit3 0)) (unit3 0) zero3
    = AddrWord.amp (transpositionWord zero3 (unit3 0)) zero3 (unit3 0) :=
  AddrWord.matrix_entry _ _ _

/-- The function-type amplitude vector of a fixed-gate word is the matrix
action of the word on that vector. -/
example (ψ : Addr3 → ℂ) :
    AddrWord.matrix (transpositionWord zero3 (unit3 0)) *ᵥ ψ
      = AddrWord.ampVec (transpositionWord zero3 (unit3 0)) ψ :=
  AddrWord.mulVec_eq_ampVec _ _

/-- A fixed-gate word permutes the amplitudes of a superposition. -/
example (ψ : Addr3 → ℂ) :
    (AddrWord.matrix (transpositionWord zero3 (unit3 0)) *ᵥ ψ) (unit3 0)
      = ψ ((AddrWord.perm (transpositionWord zero3 (unit3 0))).symm (unit3 0)) :=
  AddrWord.mulVec_apply _ _ _

/-! ## The effective amplitude and the acceptance probability on the window -/

/-- The effective amplitude of the fixed-gate whole-address routing on a
complete window state is the classical indicator of the routed state. -/
example : binaryRouteGateMatrix 0 0 1 (windowCenterAt 1 0) (legalAddr1, spec0) (legalAddr1, spec0) = 1 := by
  rw [binaryRouteGateMatrix_amp]
  have h : binaryRouteEval 0 0 1 (windowCenterAt 1 0) (legalAddr1, spec0) = (legalAddr1, spec0) := by
    decide
  simp [h]

/-- The Born probability of the fixed-gate routing is exactly the classical
indicator: the fixed-gate realisation carries no acceptance error. -/
example : Qatlib.Foundations.PureStateMath.BornProb (binaryRouteGateMatrix 0 0 1 (windowCenterAt 1 0) *ᵥ Qatlib.Foundations.PureStateMath.Ket (legalAddr1, spec0))
      (legalAddr1, spec0) = 1 := by
  rw [binaryRouteGateMatrix_bornProb]
  have h : binaryRouteEval 0 0 1 (windowCenterAt 1 0) (legalAddr1, spec0) = (legalAddr1, spec0) := by
    decide
  simp [h]

/-- The total Born mass of the fixed-gate routing is one: the acceptance
probability of the routing is preserved exactly. -/
example : (∑ y : BinaryWindow 0 0 1,
      Qatlib.Foundations.PureStateMath.BornProb (binaryRouteGateMatrix 0 0 1 (windowCenterAt 1 0) *ᵥ Qatlib.Foundations.PureStateMath.Ket (legalAddr1, spec0)) y) = 1 :=
  binaryRouteGateMatrix_mass 0 0 1 (windowCenterAt 1 0) (legalAddr1, spec0)

/-! ## The worst-case path time and space bounds -/

/-- The gate cost of one complete source step is bounded by the window
radius alone. -/
example : binaryStepGateCount 1 ≤ (2 * 1 + 1) * 10 * headQubits 1 :=
  binaryStepGateCount_bound 1

/-- The worst-case gate cost of a path of `t` complete source steps is
bounded by `t` times the per-step bound. -/
example (t : ℕ) : t * binaryStepGateCount 1
    ≤ t * ((2 * 1 + 1) * 10 * headQubits 1) :=
  binaryPathGateCount_bound 1 t

/-- The space of the native machine does not grow with the number of elapsed
steps. -/
example : nativeSpace 0 0 1 0 = nativeSpace 0 0 1 100 := rfl

/-- The physical size of one binary window is the head register, the control
register and the `2B+1` tape cells. -/
example : Qatlib.Concepts.QueryComplexity.DegreeMethod.binaryWindowQubits 0 0 1
    = headQubits 1 + finiteQubits 0 + 3 * finiteQubits 0 := rfl

/-! ## The oracle slot: execution contract and record-only charging -/

/-- The fixed verifiable oracle slot satisfies the published execution
contract. -/
example : OracleExecutionCorrect oracleSlot :=
  toOracleQTM_oracleExecutionCorrect _ _ _

/-- The oracle row of a query state is the deterministic answer row of the
record alone. -/
example (d : Qatlib.Foundations.StandardDefs.WindowSim.QtmMove) (q' : Fin 2) (b : Bool) :
    oracleDelta oracleSlot (0 : Fin 2) false d q' b
      = if d = Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay ∧ q' = 0 ∧ b = true then 1 else 0 :=
  toOracleQTM_row_of_request _ _ _ ⟨0, 0, false⟩ d q' b

/-- The oracle row of a query state does not depend on the address or on the
label of the request: two window configurations that read the same tape
symbol have the same oracle row. -/
example (c₁ c₂ : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg 1 (Fin 2) Bool)
    (hrec : c₁.tape c₁.head = c₂.tape c₂.head) (d : Qatlib.Foundations.StandardDefs.WindowSim.QtmMove) (q' : Fin 2) (b : Bool) :
    oracleDelta oracleSlot (0 : Fin 2) (c₁.tape c₁.head) d q' b
      = oracleDelta oracleSlot (0 : Fin 2) (c₂.tape c₂.head) d q' b :=
  toOracleQTM_answer_row_of_record _ _ _ c₁ c₂ hrec d q' b

/-- The query quality of a run of the oracle slot is at most the number of
steps, under the mass control of the window step of the run. -/
example {w m steps : ℕ} (x : Fin m → Bool)
    (hmass : ∀ j : ℕ, j < steps →
      ∑ c : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (Fin 2) Bool,
        Qatlib.Foundations.PureStateMath.BornProb ((oracleWindowStep (t := w) oracleSlot) ^ j *ᵥ
          Qatlib.Foundations.PureStateMath.Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w)
            (toLocalQTM nativeShift (0 : Fin 2) (by intro q a q' b; simp [nativeShift, shiftRule])
              (shiftRule_globallyWellformed (Fin 2) Bool false Move.right)) m x)) c ≤ 1) :
    oracleQueryMass (w := w) oracleSlot m steps x ≤ steps :=
  oracleQueryMass_le_steps_of_unitMass _ _ _ _ hmass

/-! ## The copy and clock program transport -/

/-- The copy program copies the input onto the address track, in reverse
order, and issues no oracle query. -/
example (xs : List Bool) (O : ℕ → List Bool → Bool) :
    (Qatlib.Foundations.ClockedOracle.StackProgram.run copyProgram O (3 * xs.length + 2)
      (Qatlib.Foundations.ClockedOracle.StackProgram.init xs)).address = xs.reverse := by
  have h := copyProgram_run xs O (Qatlib.Foundations.ClockedOracle.StackProgram.init xs) []
    rfl rfl rfl (by rfl)
  rw [h]
  simp

/-- The copy program issues no oracle query, so the copy of the input onto
the address track is not charged to the oracle. -/
example (xs : List Bool) (O : ℕ → List Bool → Bool) :
    (Qatlib.Foundations.ClockedOracle.StackProgram.run copyProgram O (3 * xs.length + 2)
      (Qatlib.Foundations.ClockedOracle.StackProgram.init xs)).log = [] := by
  rw [copyProgram_log]
  rfl

/-- The clock of the copy program advances by three ticks per input bit. -/
example (xs : List Bool) (O : ℕ → List Bool → Bool) :
    (Qatlib.Foundations.ClockedOracle.StackProgram.run copyProgram O (3 * xs.length + 2)
      (Qatlib.Foundations.ClockedOracle.StackProgram.init xs)).ticks = 3 * xs.length + 2 := by
  have h := copyProgram_run xs O (Qatlib.Foundations.ClockedOracle.StackProgram.init xs) []
    rfl rfl rfl (by rfl)
  rw [h]
  simp [Qatlib.Foundations.ClockedOracle.StackProgram.init]


/-! ## The classification of the window-step overlap

The construction consumed here is the classification layer of the published Yao
window step: the transition predicate `StepPred`, the successor configuration
`succOf`, the common-successor condition `CommonSucc` and its complete
classification `CommonSucc_classify`, and the overlap identity
`sum_over_common`.

The checks instantiate them at concrete parameters of the published model: the
three-cell window (`t = 1`) of the `nativeShift` machine of the oracle slot
above, the control states `0` and `1` of `Fin 2`, and the blank symbol `false`
of `Bool`. -/

/-- The local machine of the oracle slot above, as the published `LocalQTM`. -/
noncomputable def slotMachine : Qatlib.Foundations.StandardDefs.WindowSim.LocalQTM (Fin 2) Bool :=
  toLocalQTM nativeShift (0 : Fin 2) (by intro q a q' b; simp [nativeShift, shiftRule])
    (shiftRule_globallyWellformed (Fin 2) Bool false Move.right)

/-- A three-cell window configuration of the published model: the head in the middle
cell, the control state `q`, and a blank tape. -/
def slotCfg (q : Fin 2) : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg 1 (Fin 2) Bool :=
  ⟨⟨1, by omega⟩, q, fun _ => false⟩

/-- The window step entry at a concrete configuration is the transition-predicate
sum: the transition predicate reads the head cell, and the successor state and the
written symbol are the free parameters of the predicate. -/
example : rawWindowStep slotMachine.step (slotCfg 0) (slotCfg 0)
    = ∑ d : Qatlib.Foundations.StandardDefs.WindowSim.QtmMove, ∑ q' : Fin 2, ∑ b : Bool,
      if StepPred (slotCfg 0) (slotCfg 0) d q' b then
        slotMachine.step (slotCfg 0).state ((slotCfg 0).tape (slotCfg 0).head) d q' b
      else 0 := by
  rw [rawWindowStep_expand]

/-- The two transitions of the next check share a successor: the first transition
keeps the head in the middle cell and enters the state `1`, the second one does
the same from the other control state. -/
theorem slotCommonSucc : CommonSucc (slotCfg 0) (slotCfg 1)
    Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 false Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 false := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp [slotCfg, Qatlib.Foundations.StandardDefs.WindowSim.moveCell]
  · simp [slotCfg, Qatlib.Foundations.StandardDefs.WindowSim.moveCell, headOf]
  · intro j
    rfl

/-- The overlap of the two transitions is the product of the two amplitudes at
their common successor: the two transitions meet in the middle cell. -/
example (K : ℂ) :
    (∑ c' : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg 1 (Fin 2) Bool,
      (if StepPred (slotCfg 0) c' Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 false then K else 0) *
      (if StepPred (slotCfg 1) c' Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 false then 1 else 0))
    = K := by
  rw [sum_over_common]
  have h1 : Qatlib.Foundations.StandardDefs.WindowSim.moveCell Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay (slotCfg 0).head ≠ none := by
    simp [slotCfg, Qatlib.Foundations.StandardDefs.WindowSim.moveCell]
  have h2 : StepPred (slotCfg 1) (succOf (slotCfg 0) Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 false)
      Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 false := by
    refine ⟨?_, rfl, ?_⟩
    · simp [slotCfg, Qatlib.Foundations.StandardDefs.WindowSim.moveCell, headOf, succOf]
    · intro j
      rfl
  simp [h1, h2]

/-- Two transitions that write different symbols on the head cell have no common
successor, so their overlap vanishes. -/
example (K : ℂ) :
    (∑ c' : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg 1 (Fin 2) Bool,
      (if StepPred (slotCfg 0) c' Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 false then K else 0) *
      (if StepPred (slotCfg 1) c' Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 true then 1 else 0))
    = 0 := by
  rw [sum_over_common]
  have h1 : Qatlib.Foundations.StandardDefs.WindowSim.moveCell Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay (slotCfg 0).head ≠ none := by
    simp [slotCfg, Qatlib.Foundations.StandardDefs.WindowSim.moveCell]
  have h2 : ¬ StepPred (slotCfg 1) (succOf (slotCfg 0) Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 false)
      Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 true := by
    intro h
    obtain ⟨-, hst, ht⟩ := h
    have hmem := ht (slotCfg 0).head
    simp [slotCfg, succOf] at hmem
  simp [h1, h2]

/-- The classification of the two transitions of `slotCommonSucc`: the two heads
differ by the displacement of the two moves, which are both `stay`. -/
example : ((slotCfg 1).head.val : ℤ) = ((slotCfg 0).head.val : ℤ)
    + qtmOffset Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay - qtmOffset Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay := by
  exact (CommonSucc_classify (slotCfg 0) (slotCfg 1) Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 false
    Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 false slotCommonSucc).2.2

/-- The two heads of the classified transitions are the same cell, so the
classification is the same-cell shape. -/
example : (slotCfg 0).head = (slotCfg 1).head := by
  rfl

/-- The two successor states of the classified transitions agree. -/
example : (1 : Fin 2) = (1 : Fin 2) := by
  exact (CommonSucc_classify (slotCfg 0) (slotCfg 1) Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 false
    Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay 1 false slotCommonSucc).1

end Qatlib.NativeModelFixedGateTest

end QatlibTests.StandardModelMachineCoreRegression
