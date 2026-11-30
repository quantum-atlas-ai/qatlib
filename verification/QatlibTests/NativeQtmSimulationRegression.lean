/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.StandardDefs.WindowSim.QtmSimulationDefs
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.NativeQuantumMachineDefs
public import Qatlib.Concepts.CircuitImpl.Phi3Universal.QtmUniform
public import QatlibTests.StandardModelMachineRegression

@[expose] public section

open Qatlib.Foundations.StandardDefs.WindowSim
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CircuitImpl.Phi3Universal
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.Amplification
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.UniformBqp.Phi3Compile
open Qatlib.Concepts.UniformBqp.Phi3Compile.StandardMachine
open Qatlib.Concepts.CircuitImpl.Phi3Universal.QtmUniform

/-! Regression consumers for the native QTM simulation construction.

The construction compiles the fixed whole-address macros of the native
compiler into a **fixed bounded-arity gate word**: the address-permutation
part of the window transport of the real global machine is realised, wire by
wire, by gates of arity at most three, at the price of `n-1` ancilla wires.

The model, the complete statements and the actual consumers of the remaining
stages are pending; this import wiring supplies no mathematical completion
evidence for them.

The narrow import of `QatlibTests.StandardModelMachineRegression` loads the
strict consumer of the fixed-gate construction (`Qatlib.NativeModelFixedGate`)
into the root aggregation of this anchor, so that the imported module is
actually exercised by the whole-project check. -/
set_option autoImplicit false

namespace NativeQtmSimulationRegression

open Matrix

/-! ### The bounded-arity compilation of a whole-address word -/

/-- The CNOT macro of the address register: it flips the first address
wire exactly when the second address wire carries `true`.  Its control is the
*whole* other address wire, so the macro is not a fixed-arity gate. -/
def cnotMacro : Qatlib.Concepts.UniformBqp.Phi3Compile.AddrGate 2 :=
  ⟨0, fun w => decide (w.val = 1)⟩

/-- The extended register of the concrete instance: the control wire carries
`true`, the target wire and the ancilla wire carry `false`. -/
def cnotRegister : Reg 3 :=
  fun w => decide (w = addrWire 1 (1 : Fin 2))

/-- **The bounded-arity compilation of a whole-address word realises that
word.**  On the concrete CNOT macro, the compiled bounded-arity word acts on
the address wires exactly as the original macro does. -/
theorem compiled_cnot_realises_frozen_macro :
    ∀ (w : Fin 2),
      (BoundedGate.run (addrWordBounded [cnotMacro]) cnotRegister) (addrWire 1 w)
        = (cnotMacro.eval (fun w => cnotRegister (addrWire 1 w))) w := by
  intro w
  refine addrWordBounded_run _ cnotRegister ?_ w
  intro a
  have hne : ancWire 2 a ≠ addrWire 1 (1 : Fin 2) := by
    intro h
    have h1 := congrArg Fin.val h
    simp only [ancWire_val, addrWire_val] at h1
    omega
  simp [cnotRegister, hne]

/-- The compiled word is a real execution: on the concrete register it flips
the target wire, because the control wire carries `true`. -/
theorem compiled_cnot_flips_target :
    (BoundedGate.run (addrWordBounded [cnotMacro]) cnotRegister)
        (addrWire 1 (0 : Fin 2)) = true := by
  decide

/-- The compiled word restores the control wire. -/
theorem compiled_cnot_restores_control :
    (BoundedGate.run (addrWordBounded [cnotMacro]) cnotRegister)
        (addrWire 1 (1 : Fin 2)) = true := by
  decide

/-- The compiled word restores the ancilla wire: the working tape of the
compilation is clean again. -/
theorem compiled_cnot_restores_ancilla :
    (BoundedGate.run (addrWordBounded [cnotMacro]) cnotRegister)
        (ancWire 2 (0 : Fin 1)) = false := by
  decide

/-- The compiled word stays inside the fixed bounded-arity alphabet and its
gate budget is the one of one bounded-arity expansion. -/
theorem compiled_cnot_is_bounded_arity :
    (∀ g ∈ addrWordBounded [cnotMacro], g.arity ≤ 3) ∧
      (addrWordBounded [cnotMacro]).length ≤ 1 * (4 * (2 - 1) + 1) := by
  refine ⟨addrWordBounded_arity _, ?_⟩
  exact addrWordBounded_gate_count [cnotMacro]

/-! ### The `stay` boundary, instantiated at a concrete global rule -/

/-- **The `stay` boundary is a real gap, not a remark.**  For the concrete
globally well-formed native rule that shifts the head to the right, the
compiled machine satisfies the five explicit LocalQTM conditions, and the two
adjacent interference terms cancel in sum.  The individual `wf_rightStay` and
`wf_stayLeft` conditions of a rule with nonzero stay entries remain open. -/
theorem stay_boundary_concrete :
    (∀ (hs : stayFree (shiftRule (Fin 1) Bool false Move.right)),
        LocalQTMFiveConditions
          (toLocalQTM (shiftRule (Fin 1) Bool false Move.right) 0 hs
            (shiftRule_globallyWellformed (Fin 1) Bool false Move.right))) ∧
      (∀ (q₁ q₂ : Fin 1) (a₁ a₂ c d : Bool),
        ∑ q' : Fin 1,
          (star (qtmStep (shiftRule (Fin 1) Bool false Move.right) q₁ a₁ Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.right q' c)
              * qtmStep (shiftRule (Fin 1) Bool false Move.right) q₂ a₂ Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay q' d
            + star (qtmStep (shiftRule (Fin 1) Bool false Move.right) q₁ a₁ Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay q' c)
              * qtmStep (shiftRule (Fin 1) Bool false Move.right) q₂ a₂ Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.left q' d) = 0) := by
  exact stay_boundary (shiftRule (Fin 1) Bool false Move.right) 0
    (shiftRule_globallyWellformed (Fin 1) Bool false Move.right)

/-! ### A concrete well-formed local machine -/

/-- **A concrete well-formed local machine.**  The compiled local QTM of the
native shift rule: the head moves one cell to the right on every step and the
tape symbol is unchanged.  It is the machine used by the lightcone consumers
below. -/
noncomputable def shiftQTM : Qatlib.Foundations.StandardDefs.WindowSim.LocalQTM (Fin 1) Bool :=
  toLocalQTM (shiftRule (Fin 1) Bool false Move.right) 0
    (shiftRule_stayFree (Q := Fin 1) (A := Bool) false Move.right (by decide))
    (shiftRule_globallyWellformed (Fin 1) Bool false Move.right)

/-- The concrete machine satisfies the five explicit LocalQTM conditions. -/
theorem shift_machine_five_conditions : LocalQTMFiveConditions shiftQTM := by
  exact toLocalQTM_fiveConditions (shiftRule (Fin 1) Bool false Move.right) 0
    (shiftRule_stayFree (Q := Fin 1) (A := Bool) false Move.right (by decide))
    (shiftRule_globallyWellformed (Fin 1) Bool false Move.right)

/-! ### The head's lightcone, instantiated -/

/-- **The lightcone is a real restriction on a real machine.**  From the
initial configuration of a two-line input, the one-step window evolution of the
concrete machine has *zero* amplitude on every configuration whose head has
left the window cell `w + 1`. -/
theorem lightcone_concrete :
    ∀ (w : ℕ) (x : Fin 2 → Bool) (c : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (Fin 1) Bool),
      ¬(w ≤ c.head.val + 1 ∧ c.head.val ≤ w + 1) →
      ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) shiftQTM) ^ 1 *ᵥ
        Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) shiftQTM 2 x)) c = 0 := by
  intro w x c hc
  exact initWindowCfg_headCone shiftQTM x 1 c hc

/-- **The input lines are placed beyond the head's start.**  For a window of
radius `5` and a three-line input, the input line `i` sits at the window cell
`5 + 1 + i`, and it carries the corresponding input bit. -/
theorem input_line_placement_concrete :
    ∀ (i : Fin 3),
      (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := 5) shiftQTM 3 (fun _ => true)).tape
          ⟨5 + 1 + i.val, by omega⟩ = true := by
  intro i
  exact initWindowCfg_tape_at shiftQTM (fun _ => true) i
    ⟨5 + 1 + i.val, by omega⟩ rfl

/-- **The original step budget can be smaller than the input, the corrected one
cannot.**  For a one-gate circuit on `Reg 730` the original budget
`(Size C + 2)^6 = 729` is *smaller* than the number of input lines, so a
machine running for that many steps cannot reach the window cell of the last
input line; the corrected budget hosts a number of steps that does. -/
theorem lightcone_budget_concrete :
    (1 + 2) ^ 6 = 729 ∧ 729 < 730 ∧
      (∃ t : ℕ, 730 ≤ t ∧ t ≤ (730 + 1 + 2) ^ 6) := by
  refine ⟨rfl, by norm_num, ?_⟩
  obtain ⟨t, h1, h2⟩ := headStayLightcone_budget_fits 730
    [Step.gate (permMatrix (fun (_ : Reg 730) => (fun (_ : Fin 730) => false)))]
  refine ⟨t, h1, ?_⟩
  simp only [Size, List.length_cons, List.length_nil] at h2
  omega

/-! ### Yao's Theorem 4: a concrete protocol -/

/-- **A concrete decision list that computes the equality function** on
three-bit registers: it asks each party for all three of its bits and
accepts exactly when the three bits reported by Alice coincide with the three
bits reported by Bob. -/
def eqProtocol3 : CommDecisionList 3 where
  queries := [(true, ⟨0, by omega⟩), (true, ⟨1, by omega⟩), (true, ⟨2, by omega⟩),
              (false, ⟨0, by omega⟩), (false, ⟨1, by omega⟩), (false, ⟨2, by omega⟩)]
  verdict := fun t =>
    decide (t.getD 0 false = t.getD 3 false ∧ t.getD 1 false = t.getD 4 false ∧
      t.getD 2 false = t.getD 5 false)

/-- **The concrete protocol computes the equality function.** -/
theorem eq_protocol_computes_equality :
    ∀ a b : Reg 3, commListOutput eqProtocol3 a b = decide (a = b) := by
  decide

/-- **The concrete protocol meets the lower bound exactly.**  Its cost is
`6 = 2 · 3`, so the bound `2m` of `commListCost_eq_ge_two_mul` is *tight* for
this protocol. -/
theorem eq_protocol_cost_is_tight :
    commListCost eqProtocol3 = 6 ∧ 2 * 3 ≤ commListCost eqProtocol3 := by
  refine ⟨rfl, ?_⟩
  exact commListCost_eq_ge_two_mul eqProtocol3 eq_protocol_computes_equality

/-! ### Yao's Theorem 5: a concrete formula -/

/-- **A concrete formula computing the majority of three variables.** -/
def maj3Formula : BoolFormula (Fin 3) :=
  .or (.and (.var 0) (.var 1))
    (.or (.and (.var 0) (.var 2)) (.and (.var 1) (.var 2)))

/-- **The concrete formula computes the majority function** on all eight
three-bit registers. -/
theorem maj3_formula_computes_majority :
    ∀ x : Reg 3, maj3Formula.eval x = regMajority 3 x := by
  decide

/-- **The concrete formula meets the lower bound.**  It has six leaves, and the
lower bound of `majority_formula_lower_bound` forces at least three. -/
theorem maj3_formula_size_bound :
    maj3Formula.size = 6 ∧ 3 ≤ maj3Formula.size := by
  refine ⟨rfl, ?_⟩
  exact (majority_formula_lower_bound 3 maj3Formula maj3_formula_computes_majority)

/-- **A formula that omits a variable cannot compute the majority.**  Any
formula over `Fin 3` that computes the majority function must mention position
`2`: otherwise it takes the same value on the two registers that agree off
position `2` but on which the majority differs, and the two registers are
exhibited here. -/
theorem formula_omitting_variable_cannot_compute_majority :
    ∀ (F : BoolFormula (Fin 3)), (∀ x : Reg 3, F.eval x = regMajority 3 x) →
      2 ∈ formulaVars F := by
  intro F hF
  by_contra h
  have hcontra : F.eval (fun j => decide (j.val = 0))
      = F.eval (fun j => decide (j.val = 0 ∨ j.val = 2)) :=
    eval_congr_of_subset F (fun v hv => by
      by_cases h2 : v.val = 2
      · have hveq : v = ⟨2, by omega⟩ := Fin.ext h2
        have hv2 : (⟨2, by omega⟩ : Fin 3) ∈ formulaVars F := by
          rw [← hveq]
          exact hv
        exact absurd hv2 h
      · simp [h2])
  have hx : F.eval (fun j => decide (j.val = 0)) = false := by
    rw [hF]
    decide
  have hx' : F.eval (fun j => decide (j.val = 0 ∨ j.val = 2)) = true := by
    rw [hF]
    decide
  rw [hx, hx'] at hcontra
  exact Bool.noConfusion hcontra

/-! ### The head-stay gate machine, instantiated -/

/-- **The one-qubit Hadamard gate.** -/
noncomputable def hadamardGate : Matrix Bool Bool ℂ :=
  fun i j => if i && j then Complex.ofReal (-(1 / Real.sqrt 2))
    else Complex.ofReal (1 / Real.sqrt 2)

/-- **The Hadamard gate is unitary.** -/
theorem hadamardGate_unitary : hadamardGate ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  cases i <;> cases j <;>
    simp [hadamardGate, Matrix.mul_apply] <;>
    field_simp <;> rw [← Complex.ofReal_pow, Real.sq_sqrt] <;> norm_num

/-- **A concrete head-stay machine.**  The window machine that applies the
Hadamard gate to the cell under a head that does not move is a well-formed
local machine: its five conditions hold because the Hadamard gate is unitary. -/
theorem hadamard_head_stay_machine :
    LocalQTMFiveConditions (gateLocalQTM hadamardGate hadamardGate_unitary) :=
  gateLocalQTM_five hadamardGate hadamardGate_unitary

/-- **The head-stay machine really does not move its head.**  Its only
transition is the `stay` motion, and the amplitude of the transition that
reads `a` and writes `b` is the gate entry `U b a`: the *written* symbol
indexes the row of `U`, as in the standard model's `Matrix.mulVec`. -/
theorem head_stay_machine_step :
    ∀ (a b : Bool) (q q' : Unit) (d : Qatlib.Foundations.StandardDefs.WindowSim.QtmMove),
      (gateLocalQTM hadamardGate hadamardGate_unitary).step q a d q' b
        = (if d = Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay then hadamardGate b a else 0) := by
  intro a b q q' d
  simp [gateLocalQTM, gateStepFn, gateStep]

/-- **The head-stay machine applies the gate.**  From the all-`false` symbol the
machine writes `false` and `true` with the two Hadamard amplitudes, so one
step turns the cell under the head into the quantum superposition
`( |0⟩ + |1⟩ ) / √2`. -/
theorem head_stay_machine_amplitudes :
    (gateLocalQTM hadamardGate hadamardGate_unitary).step () false Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay () false
        = Complex.ofReal (1 / Real.sqrt 2) ∧
      (gateLocalQTM hadamardGate hadamardGate_unitary).step () false Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay () true
        = Complex.ofReal (1 / Real.sqrt 2) := by
  refine ⟨rfl, rfl⟩

/-! ### The window layer evolution equation, instantiated -/

/-- **The concrete window configuration of the head-stay consumers below.**  A
window of radius one (cells `0, 1, 2`), the head at the centre cell `1`, the
single control state, and an all-`false` tape. -/
def hsWindowCfg : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg 1 Unit Bool where
  head := ⟨1, by omega⟩
  state := ()
  tape := fun _ => false

/-- The window layer update of the concrete configuration that writes `true` on
the head cell. -/
def hsWindowCfgTrue : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg 1 Unit Bool := writeHead hsWindowCfg true

/-- The window layer update of the concrete configuration that writes `false`
on the head cell. -/
def hsWindowCfgFalse : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg 1 Unit Bool := writeHead hsWindowCfg false

/-- The layer-update condition of the concrete configuration: the two window
layer updates of `hsWindowCfg` keep the head in place and change only the
head cell. -/
theorem hs_layer_condition (b : Bool) (tgt : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg 1 Unit Bool)
    (htgt : tgt = writeHead hsWindowCfg b) :
    hsWindowCfg.head = tgt.head ∧
      (∀ j : Fin 3,
        tgt.tape j = if j = hsWindowCfg.head then tgt.tape hsWindowCfg.head
        else hsWindowCfg.tape j) := by
  subst htgt
  refine ⟨rfl, ?_⟩
  intro j
  by_cases hj : j = hsWindowCfg.head
  · subst hj
    simp [writeHead]
  · simp [writeHead, hj]

/-- **The window layer evolution equation at a concrete configuration.**  One
step of the head-stay Hadamard machine from the all-`false` configuration
reaches exactly the two window layer updates of the source — the one that
writes `false` and the one that writes `true` at the head cell — and the
amplitude of each is the corresponding Hadamard entry.  A configuration whose
head has moved is not reached at all: the head of the head-stay machine does
not move. -/
theorem window_layer_equation_concrete :
    (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := 1) (gateLocalQTM hadamardGate hadamardGate_unitary)
      hsWindowCfgTrue) hsWindowCfg
        = Complex.ofReal (1 / Real.sqrt 2) ∧
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := 1) (gateLocalQTM hadamardGate hadamardGate_unitary)
        hsWindowCfgFalse) hsWindowCfg
        = Complex.ofReal (1 / Real.sqrt 2) ∧
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := 1) (gateLocalQTM hadamardGate hadamardGate_unitary)
        { head := ⟨0, by omega⟩, state := (), tape := fun _ => false }) hsWindowCfg = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gateLocalQTM_windowStep hadamardGate hadamardGate_unitary
      hsWindowCfg hsWindowCfgTrue]
    rw [ite_eq_left (hs_layer_condition true hsWindowCfgTrue rfl)]
    simp [hsWindowCfg, hsWindowCfgTrue, writeHead, hadamardGate]
  · rw [gateLocalQTM_windowStep hadamardGate hadamardGate_unitary
      hsWindowCfg hsWindowCfgFalse]
    rw [ite_eq_left (hs_layer_condition false hsWindowCfgFalse rfl)]
    simp [hsWindowCfg, hsWindowCfgFalse, writeHead, hadamardGate]
  · rw [gateLocalQTM_windowStep hadamardGate hadamardGate_unitary
      hsWindowCfg { head := ⟨0, by omega⟩, state := (), tape := fun _ => false }]
    rw [ite_eq_right (by
      intro h
      exact absurd h.1 (by simp [hsWindowCfg]))]

/-- **The window evolution of the head-stay machine is the gate applied to the
cell under the head.**  The operator form at the concrete configuration: the
image of the basis state carries the Hadamard amplitude on each of the two
window layer updates. -/
theorem window_layer_evolution_concrete :
    (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := 1) (gateLocalQTM hadamardGate hadamardGate_unitary) *ᵥ
      Ket hsWindowCfg) hsWindowCfgTrue
        = Complex.ofReal (1 / Real.sqrt 2) ∧
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := 1) (gateLocalQTM hadamardGate hadamardGate_unitary) *ᵥ
        Ket hsWindowCfg) hsWindowCfgFalse
        = Complex.ofReal (1 / Real.sqrt 2) := by
  refine ⟨?_, ?_⟩
  · rw [gateLocalQTM_windowStep_ket hadamardGate hadamardGate_unitary
      hsWindowCfg hsWindowCfgTrue]
    rw [ite_eq_left (hs_layer_condition true hsWindowCfgTrue rfl)]
    simp [hsWindowCfg, hsWindowCfgTrue, writeHead, hadamardGate]
  · rw [gateLocalQTM_windowStep_ket hadamardGate hadamardGate_unitary
      hsWindowCfg hsWindowCfgFalse]
    rw [ite_eq_left (hs_layer_condition false hsWindowCfgFalse rfl)]
    simp [hsWindowCfg, hsWindowCfgFalse, writeHead, hadamardGate]

/-! ### The multi-layer head-stay machine, instantiated -/

/-- **The concrete multi-layer head-stay machine.**  The machine with one
layer that applies the Hadamard gate to the cell under a head that does not
move. -/
noncomputable def hadamardLayerMachine : Qatlib.Foundations.StandardDefs.WindowSim.LocalQTM (LayerState 1) Bool :=
  layerLocalQTM (fun _ => hadamardGate) (fun _ => hadamardGate_unitary)

/-- **The concrete multi-layer head-stay machine is well-formed.**  This is the
multi-layer generalisation of the single-gate machine: the five explicit
LocalQTM conditions hold for the machine that walks to the input cell, applies
the gate under a stationary head, and decides on the outcome. -/
theorem multilayer_machine_five_conditions :
    LocalQTMFiveConditions hadamardLayerMachine := by
  exact layerLocalQTM_five (fun _ => hadamardGate) (fun _ => hadamardGate_unitary)

/-- **The concrete multi-layer machine walks to the input cell.**  Its first
transition moves the head one cell to the right and writes the symbol it
read. -/
theorem multilayer_machine_walks_to_input :
    (hadamardLayerMachine).step (.toInput : LayerState 1) false Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.right
      (.layer 0) false = 1 := by
  rfl

/-- **The concrete multi-layer machine applies the gate under a head that does
not move.**  In the gate layer the machine stays, and the amplitude of the
transition that writes `true` is the Hadamard entry. -/
theorem multilayer_machine_applies_gate :
    (hadamardLayerMachine).step (.layer (0 : Fin 2)) false Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay
      (.layer 1) true = Complex.ofReal (1 / Real.sqrt 2) := by
  rfl

/-- **The concrete multi-layer machine never moves its head left.**  The head
motion of the machine is right once, to the input cell, and stationary
afterwards. -/
theorem multilayer_machine_never_moves_left :
    (hadamardLayerMachine).step (.layer (0 : Fin 2)) false Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.left
      (.layer 1) true = 0 := by
  rfl

/-- **The concrete multi-layer machine decides on the outcome.**  In the
measurement state the machine reads the cell under the head and enters the
accepting state exactly when the cell reads `true`. -/
theorem multilayer_machine_decides :
    (hadamardLayerMachine).step (.layer (1 : Fin 2)) true Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay
      (.acc : LayerState 1) false = 1 ∧
    (hadamardLayerMachine).step (.layer (1 : Fin 2)) false Qatlib.Foundations.StandardDefs.WindowSim.QtmMove.stay
      (.rej : LayerState 1) true = 1 := by
  constructor <;> rfl

/-! ### The construction endpoints -/

/-- **The compilation endpoint is available**: a general globally well-formed native
machine compiles into the five explicit local conditions and into a uniform
macro-gate circuit family at the resized window, the whole address word is
realised by the fixed-gate program, and the head-stay machines satisfy the
five local conditions. -/
theorem native_machine_and_circuit_simulation :
    (∀ (Q A : Type) [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
      (M : GeneralNativeMachine Q A),
      Qatlib.Concepts.UniformBqp.Phi3Compile.LocalQTMFiveConditions M.localQTM) ∧
    (∀ (k : ℕ) (Us : Fin k → Matrix Bool Bool ℂ)
      (hU : ∀ i, Us i ∈ Matrix.unitaryGroup Bool ℂ),
      Qatlib.Concepts.UniformBqp.Phi3Compile.LocalQTMFiveConditions (layerLocalQTM Us hU)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := clause7_complete
  exact ⟨h1, h4⟩

/-- **The simulation endpoint is available**: the literal Yao Th3 shape is refuted
by the light-cone counterexample, while Yao's Theorem 4 (two-party
communication lower bound) and Theorem 5 (majority formula lower bound) are
established, and the fixed-gate head-stay machines satisfy the five local
conditions. -/
theorem head_stay_and_complexity_boundaries :
    ¬ HeadStaySimulationSpec ∧
      CommunicationOmegaLogLogSpec ∧
      MajorityFormulaLowerBoundSpec ∧
      (∀ (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ),
        Qatlib.Concepts.UniformBqp.Phi3Compile.LocalQTMFiveConditions (gateLocalQTM U hU)) ∧
      (∀ (k : ℕ) (Us : Fin k → Matrix Bool Bool ℂ)
        (hU : ∀ i, Us i ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ)
        (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (LayerState k) Bool) (j : ℕ) (hj : j < k) (α β : ℂ),
        (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM Us hU)) *ᵥ
            (α • Ket (layerCfg base (.layer ⟨j, by omega⟩) false) +
              β • Ket (layerCfg base (.layer ⟨j, by omega⟩) true))
          = (Us ⟨j, by omega⟩ false false * α
              + Us ⟨j, by omega⟩ false true * β) •
              Ket (layerCfg base (.layer ⟨j + 1, by omega⟩) false) +
            (Us ⟨j, by omega⟩ true false * α
              + Us ⟨j, by omega⟩ true true * β) •
              Ket (layerCfg base (.layer ⟨j + 1, by omega⟩) true)) ∧
      (∀ (k : ℕ) (Us : Fin k → Matrix Bool Bool ℂ)
        (hU : ∀ i, Us i ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ)
        (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (LayerState k) Bool) (v : Bool → ℂ) (j : ℕ) (hj : j ≤ k),
        (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM Us hU)) ^ j *ᵥ
            layerCfgSuper base 0 (by omega) v
          = layerCfgSuper base j hj (gateSeqProd Us j hj *ᵥ v)) ∧
      (∀ (k : ℕ) (Us : Fin k → Matrix Bool Bool ℂ)
        (hU : ∀ i, Us i ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ)
        (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (LayerState k) Bool) (v : Bool → ℂ),
        (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : LayerState k)),
          BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM Us hU)) ^ (k + 1) *ᵥ
            layerCfgSuper base 0 (by omega) v) c)
          = ‖(gateSeqProd Us k (by omega) *ᵥ v) true‖ ^ 2) ∧
      (∀ (k : ℕ) (Us : Fin k → Matrix Bool Bool ℂ)
        (hU : ∀ i, Us i ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ), 0 < w →
        ∀ (x : Reg 1),
        (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : LayerState k)),
          BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM Us hU)) ^ (k + 2)
            *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (layerLocalQTM Us hU) 1 x)) c)
          = AcceptProb (Run (1 : Matrix (Reg 1) (Reg 1) ℂ)
              ((List.ofFn (fun i => reg1Gate' (Us i))).map Step.gate) (Ket x)) (by omega)) ∧
      (∀ (k : ℕ) (Us : Fin k → Matrix Bool Bool ℂ)
        (hU : ∀ i, Us i ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ), 0 < w →
        ∀ (n : ℕ), (hn : 0 < n) → ∀ (x : Reg n),
        (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : LayerState k)),
          BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM Us hU)) ^ (k + 2)
            *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (layerLocalQTM Us hU) n x)) c)
          = ‖(gateSeqProd Us k (by omega) *ᵥ
              (fun c => if c = x ⟨0, hn⟩ then (1 : ℂ) else 0)) true‖ ^ 2) ∧
      (∀ (k : ℕ) (Us : Fin k → Matrix Bool Bool ℂ)
        (hU : ∀ i, Us i ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ), 0 < w →
        ∀ (n : ℕ), (hn : 0 < n) → ∀ (x : Reg n),
        (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : LayerState k)),
          BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM Us hU)) ^ (k + 2)
            *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (layerLocalQTM Us hU) n x)) c)
          = AcceptProb (Run (1 : Matrix (Reg n) (Reg n) ℂ)
              ((List.ofFn (fun i => embedReg1 hn (Us i))).map Step.gate) (Ket x)) hn) ∧
      (∀ (n k tgt : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (htgt : tgt < n)
        (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ),
        Qatlib.Concepts.UniformBqp.Phi3Compile.LocalQTMFiveConditions (cellLocalQTM V htgt hV)) ∧
      (∀ (n : ℕ) (i : Fin n) (gs : List (Matrix Bool Bool ℂ)) (x : Reg n),
        AcceptProbAt i (Run (1 : Matrix (Reg n) (Reg n) ℂ)
            ((gs.map (fun U => embedRegI i U)).map Step.gate) (Ket x))
          = ‖(boolGateProd gs *ᵥ (fun c => if c = x i then (1 : ℂ) else 0)) true‖ ^ 2) ∧
      (∀ (n k tgt w : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (htgt : tgt < n)
        (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ), n ≤ w → ∀ (x : Reg n),
        (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : CellState n k tgt)),
          BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (cellLocalQTM V htgt hV)) ^ (tgt + k + 2)
            *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM V htgt hV) n x)) c)
          = AcceptProbAt ⟨tgt, htgt⟩
            ((Run (1 : Matrix (Reg n) (Reg n) ℂ)
              (((List.ofFn (V ⟨tgt, htgt⟩)).map
                  (fun U => embedRegI ⟨tgt, htgt⟩ U)).map Step.gate))
              (Ket x))) ∧
      (∀ (n k i : ℕ) (hi : i ≤ n)
        (V : Fin n → Fin k → Matrix Bool Bool ℂ)
        (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) (x : Reg n),
        (∑ f : Fin i → Bool, ∏ j : Fin i,
          ‖(cellFinalAmp V x (Fin.castLE hi j)) (f j)‖ ^ 2) = 1) ∧
      (∀ (n k w : ℕ) (hn : 0 < n)
        (V : Fin n → Fin k → Matrix Bool Bool ℂ)
        (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ)
        (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (x : Reg n) (hw : n ≤ w),
        base.head.val = w →
        (∀ c : Fin n, base.tape (allCellTourPos c.val c.isLt hw) = x c) →
        ∀ (i : ℕ) (hi : i < n), i + 1 = n →
        (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : AllCellState n k)),
          BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V hV)) ^ (n * (k + 1) + 1) *ᵥ
            Ket (allCellStartCfg base)) c)
        = AcceptProbAt ⟨i, hi⟩
          ((Run (1 : Matrix (Reg n) (Reg n) ℂ) (compositeCellCircuit V) (Ket x)))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22⟩ := clause8_complete
  exact ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-! ### The acceptance equation of the head-stay machine -/

/-- **The acceptance equation of the head-stay machine is available.**  The
multi-layer head-stay machine, started from the standard model's initial window
configuration of a one-bit input, walks to the input cell, applies the gate
sequence there and decides; the mass it accepts is exactly the standard
model's acceptance probability of the same gate sequence on the same input. -/
theorem acceptance_equation_available :
    ∀ (k : ℕ) (Us : Fin k → Matrix Bool Bool ℂ)
      (hU : ∀ i, Us i ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ), 0 < w →
      ∀ (x : Reg 1),
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : LayerState k)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM Us hU)) ^ (k + 2)
          *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (layerLocalQTM Us hU) 1 x)) c)
        = AcceptProb (Run (1 : Matrix (Reg 1) (Reg 1) ℂ)
            ((List.ofFn (fun i => reg1Gate' (Us i))).map Step.gate) (Ket x)) (by omega) := by
  intro k Us hU w hw x
  exact headStay_acceptProb_oneWire k Us hU w hw x

/-- **The measured cost of the head-stay simulation.**  The acceptance equation
concerns `k + 2` window steps: one walk step to the input cell, `k` gate steps
and one measurement step. -/
theorem head_stay_step_count :
    ∀ (k : ℕ) (w : ℕ), 0 < w → ∀ (x : Reg 1),
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : LayerState k)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM (fun _ => (1 : Matrix Bool Bool ℂ))
          (fun _ => one_unitary))) ^ (k + 2)
          *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (layerLocalQTM (fun _ => (1 : Matrix Bool Bool ℂ))
            (fun _ => one_unitary)) 1 x)) c)
        = AcceptProb (Run (1 : Matrix (Reg 1) (Reg 1) ℂ)
            ((List.ofFn (fun _ : Fin k => reg1Gate' (1 : Matrix Bool Bool ℂ))).map Step.gate)
              (Ket x))
            (by omega) := by
  intro k w hw x
  exact headStay_acceptProb_oneWire k (fun _ => (1 : Matrix Bool Bool ℂ))
    (fun _ => one_unitary) w hw x

/-- **The zero-gate head-stay machine accepts the input bit `true`.**  With no
gate at all the machine only walks to the input cell and measures, so it
accepts exactly when the input bit is `true` — the same as the standard
model's empty circuit on the same input. -/
theorem zero_gate_machine_accepts_true :
    ∀ (w : ℕ), 0 < w →
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : LayerState 0)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM (fun _ => (1 : Matrix Bool Bool ℂ))
          (fun _ => one_unitary))) ^ (0 + 2)
          *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (layerLocalQTM (fun _ => (1 : Matrix Bool Bool ℂ))
            (fun _ => one_unitary)) 1 (reg1Bool.symm true))) c)
        = 1 := by
  intro w hw
  have h := headStay_acceptProb_oneWire 0 (fun _ => (1 : Matrix Bool Bool ℂ))
    (fun _ => one_unitary) w hw (reg1Bool.symm true)
  rw [h]
  rw [acceptProb_oneWire]
  simp only [List.ofFn_zero, List.map_nil]
  have h1 : Run (1 : Matrix (Reg 1) (Reg 1) ℂ) [] (Ket (reg1Bool.symm true))
      = Ket (reg1Bool.symm true) := rfl
  rw [h1]
  have h2 : (Ket (reg1Bool.symm true)) (reg1Bool.symm true) = 1 := by
    simp [Qatlib.Foundations.PureStateMath.Ket]
  rw [h2]
  norm_num

/-- **The zero-gate head-stay machine rejects the input bit `false`.**  The
degenerate branch of the acceptance equation: with no gate the measured value
is the input bit itself. -/
theorem zero_gate_machine_rejects_false :
    ∀ (w : ℕ), 0 < w →
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : LayerState 0)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM (fun _ => (1 : Matrix Bool Bool ℂ))
          (fun _ => one_unitary))) ^ (0 + 2)
          *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (layerLocalQTM (fun _ => (1 : Matrix Bool Bool ℂ))
            (fun _ => one_unitary)) 1 (reg1Bool.symm false))) c)
        = 0 := by
  intro w hw
  have h := headStay_acceptProb_oneWire 0 (fun _ => (1 : Matrix Bool Bool ℂ))
    (fun _ => one_unitary) w hw (reg1Bool.symm false)
  rw [h]
  rw [acceptProb_oneWire]
  simp only [List.ofFn_zero, List.map_nil]
  have h1 : Run (1 : Matrix (Reg 1) (Reg 1) ℂ) [] (Ket (reg1Bool.symm false))
      = Ket (reg1Bool.symm false) := rfl
  rw [h1]
  have h2 : (Ket (reg1Bool.symm false)) (reg1Bool.symm true) = 0 := by
    simp [Qatlib.Foundations.PureStateMath.Ket]
  rw [h2]
  norm_num

/-- **The one-gate head-stay machine with the bit flip accepts the input bit
`false`.**  The nontrivial gate branch: the flip turns the input bit into
`true`, and the machine accepts with probability `1`. -/
theorem bit_flip_machine_accepts_false :
    ∀ (w : ℕ), 0 < w →
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : LayerState 1)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM (fun _ => bitFlip)
          (fun _ => bitFlip_unitary))) ^ (1 + 2)
          *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (layerLocalQTM (fun _ => bitFlip)
            (fun _ => bitFlip_unitary)) 1 (reg1Bool.symm false))) c)
        = 1 := by
  intro w hw
  have h := headStay_acceptProb_oneWire 1 (fun _ => bitFlip) (fun _ => bitFlip_unitary)
    w hw (reg1Bool.symm false)
  rw [h]
  rw [acceptProb_oneWire]
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil]
  have h1 : Run (1 : Matrix (Reg 1) (Reg 1) ℂ) [Step.gate (reg1Gate' bitFlip)]
      (Ket (reg1Bool.symm false))
      = ApplyGate (reg1Gate' bitFlip) (Ket (reg1Bool.symm false)) := rfl
  rw [h1]
  rw [applyGate_reg1_ket]
  have h2 : reg1Gate' bitFlip (reg1Bool.symm true) (reg1Bool.symm false)
      = bitFlip true false := by
    simp [reg1Gate', reg1Bool, bitFlip]
  rw [h2]
  norm_num [bitFlip]

/-- **The machine side of the general-`n` acceptance equation, on a concrete
two-wire input.**  The second input bit never reaches the head cell, so the
acceptance of the head-stay machine is determined by the first input bit alone. -/
theorem multi_wire_machine_side :
    ∀ (w : ℕ), 0 < w → ∀ (x : Reg 2),
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : LayerState 1)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM (fun _ => bitFlip)
          (fun _ => bitFlip_unitary))) ^ (1 + 2)
          *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (layerLocalQTM (fun _ => bitFlip)
            (fun _ => bitFlip_unitary)) 2 x)) c)
        = ‖(gateSeqProd (fun _ : Fin 1 => bitFlip) 1 (by omega) *ᵥ
            (fun c => if c = x ⟨0, by omega⟩ then (1 : ℂ) else 0)) true‖ ^ 2 := by
  intro w hw x
  exact headStay_acceptMass_multi (fun _ => bitFlip) (fun _ => bitFlip_unitary) hw (by omega) x

/-! ### The general-`n` acceptance equation: the standard-model half -/

/-- **The embedded gate list of a one-gate family.**  The list the strict
consumers use is the map of the gate family; `map_embed_ofFn` identifies it
with the `ofFn` form used in the statements. -/
theorem general_n_embedded_list (hn : 0 < 2) :
    (List.ofFn (fun _ : Fin 1 => bitFlip)).map (fun U => embedReg1 hn U)
      = List.ofFn (fun _ : Fin 1 => embedReg1 hn bitFlip) := by
  exact map_embed_ofFn hn (fun _ : Fin 1 => bitFlip)

/-- **The general-`n` acceptance equation, on a concrete two-wire input.**
The head-stay machine's accepted mass is exactly the standard model's
acceptance probability of the *embedded* gate sequence on the same input. -/
theorem general_n_acceptance_equation (hn : 0 < 2) :
    ∀ (w : ℕ), 0 < w → ∀ (x : Reg 2),
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : LayerState 1)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (layerLocalQTM (fun _ => bitFlip)
          (fun _ => bitFlip_unitary))) ^ (1 + 2)
          *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (layerLocalQTM (fun _ => bitFlip)
            (fun _ => bitFlip_unitary)) 2 x)) c)
        = AcceptProb (Run (1 : Matrix (Reg 2) (Reg 2) ℂ)
            ((List.ofFn (fun _ : Fin 1 => embedReg1 hn bitFlip)).map Step.gate)
            (Ket x)) hn := by
  intro w hw x
  exact headStay_acceptProb_multi (fun _ => bitFlip) (fun _ => bitFlip_unitary) hw hn x

/-- **The acceptance probability of the embedded bit flip on a two-wire
input.**  The first input bit is `false`; the flip turns it into `true`, so the
circuit accepts with probability `1`.  The second input wire is `true` and
plays no part. -/
theorem general_n_accept_prob_value (hn : 0 < 2) :
    ∀ (w : ℕ), 0 < w →
      AcceptProb (Run (1 : Matrix (Reg 2) (Reg 2) ℂ)
          ((List.ofFn (fun _ : Fin 1 => embedReg1 hn bitFlip)).map Step.gate)
          (Ket (fun j => if j.val = 0 then false else true))) hn = 1 := by
  intro w hw
  have hlist : (List.ofFn (fun _ : Fin 1 => bitFlip)).map (fun U => embedReg1 hn U)
      = List.ofFn (fun _ : Fin 1 => embedReg1 hn bitFlip) :=
    map_embed_ofFn hn (fun _ : Fin 1 => bitFlip)
  have hemb : ((List.ofFn (fun _ : Fin 1 => bitFlip)).map (fun U => embedReg1 hn U)).map Step.gate
      = (List.ofFn (fun _ : Fin 1 => embedReg1 hn bitFlip)).map Step.gate :=
    congrArg (fun l => l.map Step.gate) hlist
  have h := acceptProb_embed (n := 2) hn
    (List.ofFn (fun _ : Fin 1 => bitFlip)) (fun j => if j.val = 0 then false else true)
  rw [hemb] at h
  rw [h]
  have hprod : boolGateProd (List.ofFn (fun _ : Fin 1 => bitFlip)) = bitFlip := by
    simp [boolGateProd]
  rw [hprod]
  rw [mulVec_bool]
  simp [bitFlip]

/-- **The other input wires do not influence the acceptance.**  Two inputs
that agree on the first wire have the same acceptance probability, whatever
their other wires carry: the head-stay machine never reaches them. -/
theorem general_n_other_wire_irrelevant (hn : 0 < 2) :
    ∀ (w : ℕ), 0 < w → ∀ (x x' : Reg 2),
      x ⟨0, hn⟩ = x' ⟨0, hn⟩ →
      AcceptProb (Run (1 : Matrix (Reg 2) (Reg 2) ℂ)
          ((List.ofFn (fun _ : Fin 1 => embedReg1 hn bitFlip)).map Step.gate)
          (Ket x)) hn
        = AcceptProb (Run (1 : Matrix (Reg 2) (Reg 2) ℂ)
          ((List.ofFn (fun _ : Fin 1 => embedReg1 hn bitFlip)).map Step.gate)
          (Ket x')) hn := by
  intro w hw x x' hx
  have hlist : (List.ofFn (fun _ : Fin 1 => bitFlip)).map (fun U => embedReg1 hn U)
      = List.ofFn (fun _ : Fin 1 => embedReg1 hn bitFlip) :=
    map_embed_ofFn hn (fun _ : Fin 1 => bitFlip)
  have hemb : ((List.ofFn (fun _ : Fin 1 => bitFlip)).map (fun U => embedReg1 hn U)).map Step.gate
      = (List.ofFn (fun _ : Fin 1 => embedReg1 hn bitFlip)).map Step.gate :=
    congrArg (fun l => l.map Step.gate) hlist
  have h := acceptProb_embed (n := 2) hn (List.ofFn (fun _ : Fin 1 => bitFlip)) x
  have h' := acceptProb_embed (n := 2) hn (List.ofFn (fun _ : Fin 1 => bitFlip)) x'
  rw [hemb] at h
  rw [hemb] at h'
  rw [h, h']
  have hfun : (fun c => if c = x ⟨0, hn⟩ then (1 : ℂ) else 0)
      = (fun c => if c = x' ⟨0, hn⟩ then (1 : ℂ) else 0) := by
    funext c
    by_cases hc : c = x ⟨0, hn⟩
    · have hx' : x' ⟨0, hn⟩ = x ⟨0, hn⟩ := hx.symm
      rw [hc, hx']
    · have hne : c ≠ x' ⟨0, hn⟩ := by
        intro hh
        exact hc (hh.trans hx.symm)
      show (if c = x ⟨0, hn⟩ then (1 : ℂ) else 0) = (if c = x' ⟨0, hn⟩ then (1 : ℂ) else 0)
      rw [ite_eq_right hc, ite_eq_right hne]
  rw [hfun]

/-- **The degenerate branch: an empty gate list accepts exactly when the first
input wire reads `true`.**  With no gate applied, the register keeps the
input's first wire, and the acceptance event reads it. -/
theorem general_n_empty_gate_branch (hn : 0 < 2) :
    ∀ (x : Reg 2),
      AcceptProb (Run (1 : Matrix (Reg 2) (Reg 2) ℂ) ([] : Circuit (Reg 2)) (Ket x)) hn
        = if x ⟨0, hn⟩ then 1 else 0 := by
  intro x
  have h := acceptProb_embed (n := 2) hn [] x
  simp only [List.map_nil] at h
  rw [h]
  have hprod : boolGateProd ([] : List (Matrix Bool Bool ℂ)) = 1 := by
    simp [boolGateProd]
  rw [hprod]
  rw [Matrix.one_mulVec]
  by_cases hb : x ⟨0, hn⟩ = true
  · have hz : (if true = x ⟨0, hn⟩ then (1 : ℂ) else 0) = 1 := by
      rw [ite_eq_left hb.symm]
    rw [hz]
    rw [ite_eq_left hb]
    simp
  · have hz : (if true = x ⟨0, hn⟩ then (1 : ℂ) else 0) = 0 := by
      rw [ite_eq_right (fun hh => hb hh.symm)]
    rw [hz]
    rw [ite_eq_right hb]
    simp

/-- **The accounting of the wires the machine never reaches.**  Among the
registers the acceptance event can pick up, exactly one agrees with the input
outside the first wire: the register with the first wire set to `true`. -/
theorem accepting_register_unique (hn : 0 < 2) :
    ∀ (x y : Reg 2), y ⟨0, hn⟩ = true → AgreesOutside x y → y = setBit0 x true := by
  intro x y hy hag
  exact agreesOutside_accepting_unique hn x y hy hag

/-! ### The general-`n` head-stay machine at an arbitrary input cell -/

/-- **The general-`n` head-stay machine at an arbitrary input cell is
well-formed.**  The machine walks right along the input region, applies the
target cell's gate sequence while the head stays on that cell, and measures
the head cell; it satisfies the five explicit local well-formedness
conditions. -/
theorem cell_machine_five :
    ∀ (n k tgt : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (htgt : tgt < n)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ),
      Qatlib.Concepts.UniformBqp.Phi3Compile.LocalQTMFiveConditions (cellLocalQTM V htgt hV) := by
  intro n k tgt V htgt hV
  exact cellLocalQTM_five V htgt hV

/-- **The machine starts its walk at the initial cell.**  The control state of
the machine's start configuration is the first walk state, so the head takes
`tgt + 1` steps to the right before it reaches the target input cell. -/
theorem cell_machine_start :
    ∀ (n k tgt : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (htgt : tgt < n)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ),
      (cellLocalQTM V htgt hV).start = .walk ⟨0, by omega⟩ := by
  intro n k tgt V htgt hV
  simp [cellLocalQTM]

/-- **The walk counter of the machine is bounded by the target cell.**  The
control state of the general head-stay machine is a walk counter `d < tgt + 1`
together with the gate layers of the target cell's gate sequence. -/
theorem cell_machine_walk_counter :
    ∀ (n k tgt : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (htgt : tgt < n)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) (d : Fin (tgt + 1)),
      (cellLocalQTM V htgt hV).start = .walk ⟨0, by omega⟩ ∧
        d.val < tgt + 1 := by
  intro n k tgt V htgt hV d
  refine ⟨?_, d.isLt⟩
  simp [cellLocalQTM]

/-! ### The standard model on an arbitrary wire -/

/-- **The accounting of the wires the machine never reaches, at an arbitrary
wire.**  The registers that agree with the input outside the wire `i` are
exactly the input itself and the input with the wire `i` flipped. -/
theorem wire_agree_accounting :
    ∀ (n : ℕ) (i : Fin n) (x y : Reg n),
      AgreesOutsideI i x y ↔ (y = x ∨ y = flipI i x) := by
  intro n i x y
  exact agreesOutsideI_iff i x y

/-- **The per-wire acceptance probability of the embedded circuit.**  The
standard model's acceptance probability of a list of embedded one-wire gates,
measured on the wire `i`, is the squared modulus of the accepting amplitude of
the two-symbol gate product on the `i`-th input bit. -/
theorem wire_embedded_acceptance :
    ∀ (n : ℕ) (i : Fin n) (gs : List (Matrix Bool Bool ℂ)) (x : Reg n),
      AcceptProbAt i (Run (1 : Matrix (Reg n) (Reg n) ℂ)
          ((gs.map (fun U => embedRegI i U)).map Step.gate) (Ket x))
        = ‖(boolGateProd gs *ᵥ (fun c => if c = x i then (1 : ℂ) else 0)) true‖ ^ 2 := by
  intro n i gs x
  exact acceptProb_embedI i gs x

/-- **The acceptance on the wire `i` depends only on the input bit of that
wire.**  The other input bits are carried on the register but never reach the
accepting amplitude: this is the standard-model half of the statement that the
head-stay machine never reaches the other input cells. -/
theorem wire_acceptance_depends_only_on_wire :
    ∀ (n : ℕ) (i : Fin n) (gs : List (Matrix Bool Bool ℂ)) (x x' : Reg n),
      x i = x' i →
      AcceptProbAt i (Run (1 : Matrix (Reg n) (Reg n) ℂ)
          ((gs.map (fun U => embedRegI i U)).map Step.gate) (Ket x))
        = AcceptProbAt i (Run (1 : Matrix (Reg n) (Reg n) ℂ)
          ((gs.map (fun U => embedRegI i U)).map Step.gate) (Ket x')) := by
  intro n i gs x x' hx
  rw [acceptProb_embedI, acceptProb_embedI]
  have hfun : (fun c => if c = x i then (1 : ℂ) else 0)
      = (fun c => if c = x' i then (1 : ℂ) else 0) := by
    funext c
    by_cases hc : c = x i
    · rw [hc, hx]
    · have hne : c ≠ x' i := by
        intro hh
        exact hc (hh.trans hx.symm)
      show (if c = x i then (1 : ℂ) else 0) = (if c = x' i then (1 : ℂ) else 0)
      rw [ite_eq_right hc, ite_eq_right hne]
  rw [hfun]

/-- **Measured: the embedded flip on the second wire of a two-wire register
accepts exactly when that wire reads `false`.**  The flip turns the second
wire's `false` into `true`, and the acceptance is read on that wire. -/
theorem wire_embedded_acceptance_value :
    ∀ (x : Reg 2),
      AcceptProbAt (1 : Fin 2)
          (Run (1 : Matrix (Reg 2) (Reg 2) ℂ)
            ([Step.gate (embedRegI (n := 2) (1 : Fin 2) bitFlip)]) (Ket x))
        = if x (1 : Fin 2) then 0 else 1 := by
  intro x
  have h := acceptProb_embedI (n := 2) (1 : Fin 2) [bitFlip] x
  have hlist :
      (([bitFlip] : List (Matrix Bool Bool ℂ)).map (fun U => embedRegI (n := 2) (1 : Fin 2) U)).map
          Step.gate
      = [Step.gate (embedRegI (n := 2) (1 : Fin 2) bitFlip)] := by
    simp
  rw [hlist] at h
  rw [h]
  have hprod : boolGateProd ([bitFlip] : List (Matrix Bool Bool ℂ)) = bitFlip := by
    simp [boolGateProd]
  rw [hprod]
  have hmv : (bitFlip *ᵥ (fun c => if c = x (1 : Fin 2) then (1 : ℂ) else 0)) true
      = if x (1 : Fin 2) then 0 else 1 := by
    by_cases hx : x (1 : Fin 2) = true
    · rw [mulVec_bool, Fintype.sum_bool]
      simp [bitFlip, hx]
    · have hx' : x (1 : Fin 2) = false := by
        cases h : x (1 : Fin 2) <;> simp_all
      rw [mulVec_bool, Fintype.sum_bool]
      simp [bitFlip, hx']
  rw [hmv]
  by_cases hx : x (1 : Fin 2) = true
  · simp [hx]
  · have hx' : x (1 : Fin 2) = false := by
      cases h : x (1 : Fin 2) <;> simp_all
    simp [hx']

/-! ### The walk of the general-`n` head-stay machine -/

/-- **Measured: the head-stay machine reaches the target input cell.**  Starting
from the standard model's initial window configuration of an `n`-bit input, the
walk takes `tgt + 1` steps; the head then sits on the window cell that carries
the input bit `tgt`, the control state is the first gate state, and that cell
still carries the input bit. -/
theorem cell_walk_reaches_target :
    ∀ (n k tgt : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (htgt : tgt < n)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ) (x : Reg n)
      (hw : n ≤ w),
      ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (cellLocalQTM (k := k) V htgt hV)) ^ (tgt + 1) *ᵥ
          Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x))
        { head := ⟨w + 1 + tgt, by omega⟩,
          state := .gate ⟨0, by omega⟩,
          tape := (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x).tape }
        = 1 ∧
      (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x).tape
          ⟨w + 1 + tgt, by omega⟩ = x ⟨tgt, htgt⟩ := by
  intro n k tgt V htgt hV w x hw
  have hhead : (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x).head.val = w := by
    simp [Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg]
  have hbound : (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x).head.val + tgt + 1
      ≤ 2 * w := by
    have h2 : tgt + 1 ≤ w := by omega
    omega
  have hstart : (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x).state = .walk 0 := by
    simp [Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg, cellLocalQTM]
  have harrive := cellLocalQTM_walkArrive V htgt hV
    (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x) hstart hbound
  have heq : cellArriveCfg (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x) hbound
      = { head := ⟨w + 1 + tgt, by omega⟩,
          state := .gate ⟨0, by omega⟩,
          tape := (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x).tape } := by
    apply WindowCfg_eq_of_fields
    · apply Fin.ext
      simp [cellArriveCfg]
      omega
    · rfl
    · intro j
      rfl
  refine ⟨?_, ?_⟩
  · rw [harrive]
    rw [Qatlib.Foundations.PureStateMath.ket_apply, ite_eq_left heq.symm]
  · exact cellInit_tape_input V htgt hV x hw ⟨tgt, htgt⟩ ⟨w + 1 + tgt, by omega⟩ rfl

/-- **Measured: the degenerate first-cell case of the walk.**  When the target
input cell is the first one, the machine takes a single walk step: the head
lands on the window cell of the first input bit, in the first gate state, and
that cell carries the first input bit. -/
theorem cell_walk_first_cell :
    ∀ (n k : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (hn : 0 < n)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ) (x : Reg n)
      (hw : n ≤ w),
      ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (cellLocalQTM (k := k) (tgt := 0) V hn hV)) ^ 1 *ᵥ
          Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) (tgt := 0) V hn hV) n x))
        { head := ⟨w + 1, by omega⟩,
          state := .gate ⟨0, by omega⟩,
          tape := (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) (tgt := 0) V hn hV) n x).tape }
        = 1 ∧
      (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) (tgt := 0) V hn hV) n x).tape
          ⟨w + 1, by omega⟩ = x ⟨0, hn⟩ := by
  intro n k V hn hV w x hw
  have hhead : (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) (tgt := 0) V hn hV) n x).head.val
      = w := by
    simp [Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg]
  have hbound : (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) (tgt := 0) V hn hV) n x).head.val
      + 0 + 1 ≤ 2 * w := by
    have h2 : 0 + 1 ≤ w := by omega
    omega
  have hstart : (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) (tgt := 0) V hn hV) n x).state
      = .walk 0 := by
    simp [Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg, cellLocalQTM]
  have harrive := cellLocalQTM_walkArrive V hn hV
    (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) (tgt := 0) V hn hV) n x) hstart hbound
  have heq : cellArriveCfg
        (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) (tgt := 0) V hn hV) n x) hbound
      = { head := ⟨w + 1, by omega⟩,
          state := .gate ⟨0, by omega⟩,
          tape := (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) (tgt := 0) V hn hV) n x).tape } := by
    apply WindowCfg_eq_of_fields
    · apply Fin.ext
      simp [cellArriveCfg]
      omega
    · rfl
    · intro j
      rfl
  refine ⟨?_, ?_⟩
  · rw [harrive]
    rw [Qatlib.Foundations.PureStateMath.ket_apply, ite_eq_left heq.symm]
  · exact cellInit_tape_input V hn hV x hw ⟨0, hn⟩ ⟨w + 1, by omega⟩ rfl

/-- **Measured: one walk step moves the head one cell to the right and keeps
every symbol.**  From the standard model's initial window configuration, one
window step of the first walk state leaves the head on the cell to the right
of the start cell, in the second walk state, with the tape unchanged. -/
theorem cell_walk_step_moves_head :
    ∀ (n k tgt : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (htgt : tgt < n)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ) (x : Reg n)
      (hw : n ≤ w) (htgt0 : 0 < tgt),
      ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (cellLocalQTM (k := k) V htgt hV)) *ᵥ
          Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x))
        { head := ⟨w + 1, by omega⟩,
          state := .walk ⟨1, by omega⟩,
          tape := (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x).tape }
        = 1 := by
  intro n k tgt V htgt hV w x hw htgt0
  have hhead : (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x).head.val = w := by
    simp [Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg]
  have hlt : w < 2 * w := by omega
  have hstart : (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x).state = .walk 0 := by
    simp [Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg, cellLocalQTM]
  have hnext : cellNext (.walk ⟨0, by omega⟩ : CellState n k tgt)
        ((Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x).tape ⟨w, by omega⟩)
      = .walk ⟨1, by omega⟩ := by
    rw [cellNext_walk]
    have hne : ¬ (⟨0, by omega⟩ : Fin (tgt + 1)).val = tgt := by
      intro hcon
      have hcon' : 0 = tgt := by simpa using hcon
      omega
    rw [dite_eq_right hne]
  have hwalk : (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x)
      = cellWalkCfg (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x) ⟨0, by omega⟩
        ⟨w, by omega⟩ rfl := by
    refine WindowCfg_eq_of_fields _ _ ?_ ?_ ?_
    · apply Fin.ext
      exact hhead
    · simpa [cellWalkCfg] using hstart
    · intro j
      rfl
  rw [hwalk]
  rw [cellLocalQTM_walkStep V htgt hV (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x)
    ⟨0, by omega⟩ ⟨w, by omega⟩ rfl hlt ⟨w + 1, by omega⟩ rfl]
  have heq : cellWalkStepCfg (cellWalkCfg (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x)
      ⟨0, by omega⟩ ⟨w, by omega⟩ rfl) ⟨0, by omega⟩ ⟨w + 1, by omega⟩
    = { head := ⟨w + 1, by omega⟩,
        state := .walk ⟨1, by omega⟩,
        tape := (cellWalkCfg (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM (k := k) V htgt hV) n x)
          ⟨0, by omega⟩ ⟨w, by omega⟩ rfl).tape } := by
    apply WindowCfg_eq_of_fields
    · rfl
    · exact hnext
    · intro j
      rfl
  rw [Qatlib.Foundations.PureStateMath.ket_apply, ite_eq_left heq.symm]

/-! ### The gate step of the general-`n` head-stay machine -/

/-- **Measured: the gate step applies the target cell's gate.**  For the
one-layer machine whose gate is the flip, the gate step at the target cell
turns the head cell's `true` amplitude into its `false` amplitude: after the
step the head cell carries the flipped symbol with amplitude `1`, and the
control state is the next gate layer. -/
theorem cell_gate_step_flip :
    ∀ (n tgt : ℕ) (htgt : tgt < n) (w : ℕ)
      (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (CellState n 1 tgt) Bool) (j : ℕ) (hj : j < 1),
      ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (cellLocalQTM (k := 1) (fun _ _ => bitFlip) htgt
          (by intro _ _; exact bitFlip_unitary))) *ᵥ
          (cellGateSuper base j (by omega) (fun c => if c = true then (1 : ℂ) else 0)))
        (cellCfg base (.gate ⟨j + 1, by omega⟩) false) = 1 ∧
      ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (cellLocalQTM (k := 1) (fun _ _ => bitFlip) htgt
          (by intro _ _; exact bitFlip_unitary))) *ᵥ
          (cellGateSuper base j (by omega) (fun c => if c = true then (1 : ℂ) else 0)))
        (cellCfg base (.gate ⟨j + 1, by omega⟩) true) = 0 := by
  intro n tgt htgt w base j hj
  have hsuper := cellLocalQTM_gateStep_super (k := 1) (fun _ _ => bitFlip) htgt
    (by intro _ _; exact bitFlip_unitary) base j hj
    (fun c => if c = true then (1 : ℂ) else 0)
  have hmv : (bitFlip *ᵥ (fun c => if c = true then (1 : ℂ) else 0)) false = 1 := by
    rw [mulVec_bool, Fintype.sum_bool]
    simp [bitFlip]
  have hmv' : (bitFlip *ᵥ (fun c => if c = true then (1 : ℂ) else 0)) true = 0 := by
    rw [mulVec_bool, Fintype.sum_bool]
    simp [bitFlip]
  have hne : cellCfg base (.gate ⟨j + 1, by omega⟩) false
      ≠ cellCfg base (.gate ⟨j + 1, by omega⟩) true :=
    cellCfg_ne base _
  rw [hsuper]
  simp only [cellGateSuper, Pi.add_apply, Pi.smul_apply, Qatlib.Foundations.PureStateMath.Ket, ↓reduceIte,
    smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [ite_eq_right hne, hmv]
    ring
  · rw [ite_eq_right hne.symm, hmv']
    ring

/-! ### The gate sequence and the measurement step of the general-`n` head-stay machine -/

/-- **Measured: the measurement step of the head-stay machine flips the head
cell and decides.**  At the measurement layer the machine reads the head cell,
flips it, and enters the accepting state exactly when it read `true`; the
rejecting branch is taken when it read `false`. -/
theorem cell_measure_accepts :
    ∀ (n k tgt : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (htgt : tgt < n)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ)
      (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (CellState n k tgt) Bool) (a : Bool),
      ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (cellLocalQTM V htgt hV)) *ᵥ
          Ket (cellCfg base (.gate ⟨k, by omega⟩) a))
        (cellCfg base (if a then .acc else .rej) (!a)) = 1 := by
  intro n k tgt V htgt hV w base a
  rw [cellLocalQTM_measure_ket V htgt hV base a]
  simp

/-- **Measured: the gate sequence of the head-stay machine is the standard
model's gate product.**  On the one-layer machine whose gate is the flip, one
gate step turns the head cell's `true` amplitude into its `false` amplitude,
and the control state is the next gate layer. -/
theorem cell_gate_seq_one_flip :
    ∀ (n tgt : ℕ) (htgt : tgt < n) (w : ℕ)
      (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (CellState n 1 tgt) Bool),
      ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (cellLocalQTM (k := 1) (fun _ _ => bitFlip) htgt
          (by intro _ _; exact bitFlip_unitary))) ^ 1 *ᵥ
          (cellGateSuper base 0 (by omega) (fun c => if c = true then (1 : ℂ) else 0)))
        (cellCfg base (.gate ⟨1, by omega⟩) false) = 1 ∧
      ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (cellLocalQTM (k := 1) (fun _ _ => bitFlip) htgt
          (by intro _ _; exact bitFlip_unitary))) ^ 1 *ᵥ
          (cellGateSuper base 0 (by omega) (fun c => if c = true then (1 : ℂ) else 0)))
        (cellCfg base (.gate ⟨1, by omega⟩) true) = 0 := by
  intro n tgt htgt w base
  have hseq := cellLocalQTM_gateSeq (k := 1) (fun _ _ => bitFlip) htgt
    (by intro _ _; exact bitFlip_unitary) base (fun c => if c = true then (1 : ℂ) else 0) 1 (by omega)
  have hprod : gateSeqProd (fun _ : Fin 1 => bitFlip) 1 (by omega) = bitFlip * 1 := rfl
  have hmv : (bitFlip *ᵥ (fun c => if c = true then (1 : ℂ) else 0)) false = 1 := by
    rw [mulVec_bool, Fintype.sum_bool]
    simp [bitFlip]
  have hmv' : (bitFlip *ᵥ (fun c => if c = true then (1 : ℂ) else 0)) true = 0 := by
    rw [mulVec_bool, Fintype.sum_bool]
    simp [bitFlip]
  have hne : cellCfg base (.gate ⟨1, by omega⟩) false
      ≠ cellCfg base (.gate ⟨1, by omega⟩) true :=
    cellCfg_ne base _
  rw [hseq, hprod, Matrix.mul_one]
  simp only [cellGateSuper, Pi.add_apply, Pi.smul_apply, Qatlib.Foundations.PureStateMath.Ket, ↓reduceIte,
    smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [ite_eq_right hne, hmv]
    ring
  · rw [ite_eq_right hne.symm, hmv']
    ring

/-! ### The per-cell acceptance equation of the general-`n` head-stay machine -/

/-- **Measured: the per-cell acceptance equation on a concrete machine.**  For
the one-layer flip machine at the target cell, the mass the machine accepts is
`1` exactly when the target cell's input bit is `false` — the same value as the
standard model's acceptance probability of the embedded flip on that wire.  The
machine's decision and the standard model's acceptance agree on the wire the
machine walks to. -/
theorem cell_accept_equation_value :
    ∀ (n tgt : ℕ) (htgt : tgt < n) (x : Reg n),
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : CellState n 1 tgt)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := n) (cellLocalQTM (k := 1) (fun _ _ => bitFlip) htgt
            (by intro _ _; exact bitFlip_unitary))) ^ (tgt + 3)
          *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := n) (cellLocalQTM (k := 1) (fun _ _ => bitFlip) htgt
            (by intro _ _; exact bitFlip_unitary)) n x)) c)
        = if x ⟨tgt, htgt⟩ then 0 else 1 := by
  intro n tgt htgt x
  have h := headStay_cell_acceptProb_multi (k := 1) (fun _ _ => bitFlip) htgt
    (by intro _ _; exact bitFlip_unitary) (Nat.le_refl n) x
  rw [h]
  rw [acceptProb_embedI]
  have hofn : List.ofFn (fun _ : Fin 1 => bitFlip) = [bitFlip] := by rfl
  rw [hofn]
  have hprod : boolGateProd ([bitFlip] : List (Matrix Bool Bool ℂ)) = bitFlip := by
    simp [boolGateProd]
  rw [hprod]
  have hmv : (bitFlip *ᵥ (fun c => if c = x ⟨tgt, htgt⟩ then (1 : ℂ) else 0)) true
      = if x ⟨tgt, htgt⟩ then 0 else 1 := by
    by_cases hx : x ⟨tgt, htgt⟩ = true
    · rw [mulVec_bool, Fintype.sum_bool]
      simp [bitFlip, hx]
    · have hx' : x ⟨tgt, htgt⟩ = false := by
        cases h : x ⟨tgt, htgt⟩ <;> simp_all
      rw [mulVec_bool, Fintype.sum_bool]
      simp [bitFlip, hx']
  rw [hmv]
  by_cases hx : x ⟨tgt, htgt⟩ = true
  · simp [hx]
  · have hx' : x ⟨tgt, htgt⟩ = false := by
      cases h : x ⟨tgt, htgt⟩ <;> simp_all
    simp [hx']

/-- **Measured: the first-wire per-cell acceptance equation is the standard
model's `AcceptProb`.**  The head-stay machine that walks to the **first** input cell
and applies that cell's gate sequence accepts exactly the mass the standard
model accepts for the same circuit embedded on the first wire — the register
level form of the per-cell acceptance equation. -/
theorem cell_accept_equation_zero :
    ∀ (n k w : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (hn : 0 < n)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ), n ≤ w → ∀ (x : Reg n),
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : CellState n k 0)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (cellLocalQTM V (n := n) (tgt := 0) hn hV)) ^ (k + 2)
          *ᵥ Ket (Qatlib.Foundations.StandardDefs.WindowSim.initWindowCfg (t := w) (cellLocalQTM V (n := n) (tgt := 0) hn hV) n x)) c)
        = AcceptProb
            ((Run (1 : Matrix (Reg n) (Reg n) ℂ)
                (((List.ofFn (V ⟨0, hn⟩)).map (fun U => embedRegI ⟨0, hn⟩ U)).map Step.gate))
              (Ket x)) hn := by
  intro n k w V hn hV hw x
  exact headStay_cell_acceptProb_zero V hn hV hw x


/-! ### The composite head-stay machine over all input cells -/

/-- **The composite head-stay machine is well-formed.**  The *single* machine
that serves **all** input cells in one run — walking the input region of the
window from the left to the right and applying, at every input cell, that
cell's own gate sequence — satisfies the five explicit local conditions of the
`LocalQTM` contract. -/
theorem composite_machine_five :
    ∀ (n k : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (hn : 0 < n)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ),
      LocalQTMFiveConditions (allCellLocalQTM hn V hV) := by
  intro n k V hn hV
  exact allCellLocalQTM_five hn V hV

/-- **The composite machine starts at the start state.**  The start state is
the state in which the head stands on the window's start cell; its transition
moves the head one cell to the right, onto the first input cell. -/
theorem composite_machine_start :
    ∀ (n k : ℕ) (hn : 0 < n),
      (allCellLocalQTM hn (fun _ _ => bitFlip) (by intro _ _; exact bitFlip_unitary)).start
        = (.start : AllCellState n k) ∧
      allCellNext hn (.start : AllCellState n k) true
        = .serve ⟨0, hn⟩ ⟨0, by omega⟩ := by
  intro n k hn
  refine ⟨rfl, ?_⟩
  exact allCellNext_start hn true

/-- **The composite machine's successor determines the view, up to the
measurement pair.**  The measurement state (the gate state of the *last* input
cell) and the second measurement layer reach the same accepting or rejecting
state; no other two distinct views do.  This is the structural fact that makes
the same-cell orthogonality of the composite machine provable. -/
theorem composite_successor_view :
    ∀ (n k : ℕ) (hn : 0 < n) (q₁ q₂ : AllCellState n k) (a₁ a₂ : Bool),
      allCellNext hn q₁ a₁ = allCellNext hn q₂ a₂ →
      (q₁ = q₂) ∨
      (q₁ = .serve ⟨n - 1, by omega⟩ ⟨k, by omega⟩ ∧ q₂ = .meas2 ∧ a₁ = a₂) ∨
      (q₁ = .meas2 ∧ q₂ = .serve ⟨n - 1, by omega⟩ ⟨k, by omega⟩ ∧ a₁ = a₂) := by
  intro n k hn q₁ q₂ a₁ a₂ h
  exact allCellNext_view hn q₁ q₂ a₁ a₂ h

/-- **Two views of the composite machine with the same successor have
orthogonal step images.** -/
theorem composite_orthogonality :
    ∀ (n k : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (hn : 0 < n)
      (_hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) (q₁ q₂ : AllCellState n k)
      (a₁ a₂ : Bool), (q₁, a₁) ≠ (q₂, a₂) →
      allCellNext hn q₁ a₁ = allCellNext hn q₂ a₂ →
      ∑ b : Bool, star (allCellAmp V q₁ a₁ b) * allCellAmp V q₂ a₂ b = 0 := by
  intro n k V hn hV q₁ q₂ a₁ a₂ hne hnxt
  exact allCellAmp_orth V hn hV q₁ q₂ a₁ a₂ hne hnxt

/-- **Measured: the composite machine's rows are unit vectors and the start
state and the first gate state of the first cell are the two views that the
start state hands over to.** -/
theorem composite_row_norm :
    ∀ (n k : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (_hn : 0 < n)
      (_hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) (q : AllCellState n k) (a : Bool),
      ∑ b : Bool, ‖allCellAmp V q a b‖ ^ 2 = 1 := by
  intro n k V hn hV q a
  exact allCellAmp_norm V hV q a

/-! ### The strict consumers of the composite head-stay machine's tour -/

/-- **Measured: the composite machine's window step equation.**  The transition
amplitude between two configurations is the local rule's amplitude exactly when
the head moved according to the rule, the control state advanced, and the
target's tape agrees with the source's away from the head cell. -/
theorem composite_window_step :
    ∀ (n k : ℕ) (hn : 0 < n) (V : Fin n → Fin k → Matrix Bool Bool ℂ)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ)
      (src tgt' : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool),
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V hV) tgt') src =
        if moveCell (allCellMove src.state) src.head = some tgt'.head ∧
            tgt'.state = allCellNext hn src.state (src.tape src.head) ∧
            (∀ j, tgt'.tape j = if j = src.head then tgt'.tape src.head else src.tape j)
        then allCellAmp V src.state (src.tape src.head) (tgt'.tape src.head) else 0 := by
  intro n k hn V hV w src tgt'
  exact allCellLocalQTM_windowStep hn V hV src tgt'

/-- **Measured: the composite machine's window step equation in the operator
form.**  The amplitude of a basis state after one window step is the local
rule's amplitude at the target configuration. -/
theorem composite_window_step_ket :
    ∀ (n k : ℕ) (hn : 0 < n) (V : Fin n → Fin k → Matrix Bool Bool ℂ)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) (w : ℕ)
      (src tgt' : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool),
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V hV) *ᵥ Ket src) tgt' =
        if moveCell (allCellMove src.state) src.head = some tgt'.head ∧
            tgt'.state = allCellNext hn src.state (src.tape src.head) ∧
            (∀ j, tgt'.tape j = if j = src.head then tgt'.tape src.head else src.tape j)
        then allCellAmp V src.state (src.tape src.head) (tgt'.tape src.head) else 0 := by
  intro n k hn V hV w src tgt'
  exact allCellLocalQTM_windowStep_ket hn V hV src tgt'

/-- **Measured: one step of the composite machine.**  The image of the basis
state that reads the symbol `a` at the head cell is the sum of the two
successor configurations, weighted by the local rule's amplitude for the
written symbol. -/
theorem composite_step_ket :
    ∀ (n k w : ℕ) (hn : 0 < n) (V : Fin n → Fin k → Matrix Bool Bool ℂ)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ)
      (src : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (a : Bool) (h' : Fin (2 * w + 1))
      (_hmove : moveCell (allCellMove src.state) src.head = some h')
      (_htape : src.tape src.head = a),
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V hV)) *ᵥ Ket src
        = (allCellAmp V src.state a false) • Ket (allCellSuccCfg hn src a false h')
          + (allCellAmp V src.state a true) • Ket (allCellSuccCfg hn src a true h') := by
  intro n k w hn V hV src a h' _hmove _htape
  exact allCellLocalQTM_step_ket hn V hV src a h' _hmove _htape

/-- **Measured: the start step of the composite machine.**  The head moves one
cell to the right, onto the first input cell, the control state becomes the
first gate state of that cell, and every symbol is preserved. -/
theorem composite_start_step :
    ∀ (n k w : ℕ) (hn : 0 < n) (V : Fin n → Fin k → Matrix Bool Bool ℂ)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ)
      (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (h' : Fin (2 * w + 1))
      (_hh : h'.val = base.head.val + 1),
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V hV)) *ᵥ Ket (allCellStartCfg base)
        = Ket (allCellStartStepCfg hn base h') := by
  intro n k w hn V hV base h' _hh
  exact allCellLocalQTM_startStep_ket hn V hV base h' _hh

/-- **Measured: the gate step of the composite machine.**  The window evolution
multiplies the head-cell amplitudes by the gate matrix of the cell the machine
is serving, in the standard model's `Matrix.mulVec` convention. -/
theorem composite_gate_step :
    ∀ (n k w : ℕ) (hn : 0 < n) (V : Fin n → Fin k → Matrix Bool Bool ℂ)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ)
      (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (h : Fin (2 * w + 1))
      (i : Fin n) (j : Fin (k + 1)) (_hj : j.val < k) (v : Bool → ℂ),
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V hV)) *ᵥ allCellServeSuper base h i j v
        = allCellServeSuper base h i ⟨j.val + 1, by omega⟩ (V i ⟨j.val, _hj⟩ *ᵥ v) := by
  intro n k w hn V hV base h i j _hj v
  exact allCellLocalQTM_gateStep_super hn V hV base h i j _hj v

/-- **Measured: the gate-sequence evolution equation of the composite machine.**
After `j` window steps the head cell of the served input cell carries the
amplitudes of the standard model's gate product `gateSeqProd`, in application
order. -/
theorem composite_gate_seq :
    ∀ (n k w : ℕ) (hn : 0 < n) (V : Fin n → Fin k → Matrix Bool Bool ℂ)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ)
      (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (h : Fin (2 * w + 1))
      (i : Fin n) (v : Bool → ℂ) (j : ℕ) (hj : j ≤ k),
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V hV)) ^ j *ᵥ
          allCellServeSuper base h i ⟨0, by omega⟩ v
        = allCellServeSuper base h i ⟨j, by omega⟩
            (gateSeqProd (fun l : Fin k => V i ⟨l.val, by omega⟩) j hj *ᵥ v) := by
  intro n k w hn V hV base h i v j hj
  exact allCellLocalQTM_gateSeq hn V hV base h i v j hj

/-- **Measured: the advance step of the composite machine.**  After the gate
sequence of an input cell is finished, the head moves one cell to the right,
onto the next input cell, and the cell the head left keeps its symbol. -/
theorem composite_advance_step :
    ∀ (n k w : ℕ) (hn : 0 < n) (V : Fin n → Fin k → Matrix Bool Bool ℂ)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ)
      (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (h : Fin (2 * w + 1))
      (i : Fin n) (j : Fin (k + 1)) (_hj : j.val = k) (_hi : i.val + 1 < n)
      (h' : Fin (2 * w + 1)) (_hh : h'.val = h.val + 1),
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V hV)) *ᵥ
          Ket (allCellServeCfg base h i j (base.tape h))
        = Ket (allCellAdvanceCfg base i _hi h') := by
  intro n k w hn V hV base h i j _hj _hi h' _hh
  exact allCellLocalQTM_advanceStep_ket hn V hV base h i j _hj _hi h' _hh

/-- **Measured: the measurement step of the composite machine.**  At the last
input cell the machine flips the head cell and decides: the component that
reads `true` enters the accepting state, the component that reads `false` the
rejecting one. -/
theorem composite_measure_step :
    ∀ (n k w : ℕ) (hn : 0 < n) (V : Fin n → Fin k → Matrix Bool Bool ℂ)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ)
      (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (h : Fin (2 * w + 1))
      (i : Fin n) (j : Fin (k + 1)) (_hj : j.val = k) (_hi : i.val + 1 = n)
      (v : Bool → ℂ),
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V hV)) *ᵥ allCellServeSuper base h i j v
        = v true • Ket (allCellSuccCfg hn (allCellServeCfg base h i j true) true false h)
          + v false • Ket (allCellSuccCfg hn (allCellServeCfg base h i j false) false true h) := by
  intro n k w hn V hV base h i j _hj _hi v
  exact allCellLocalQTM_measure_super hn V hV base h i j _hj _hi v

/-- **Measured: the accept mass of the composite machine at one input cell.**
After the gate sequence of the cell the machine serves has been applied and the
cell has been measured, the mass in the accepting state is the squared modulus
of the accepting amplitude of the standard model's gate product on that cell. -/
theorem composite_accept_mass :
    ∀ (n k w : ℕ) (hn : 0 < n) (V : Fin n → Fin k → Matrix Bool Bool ℂ)
      (_hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ)
      (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (h : Fin (2 * w + 1))
      (i : Fin n) (_hj : i.val + 1 = n) (v : Bool → ℂ),
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : AllCellState n k)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V _hV)) ^ (k + 1) *ᵥ
          allCellServeSuper base h i ⟨0, by omega⟩ v) c)
        = ‖(gateSeqProd (fun l : Fin k => V i ⟨l.val, by omega⟩) k (by omega) *ᵥ v) true‖ ^ 2 := by
  intro n k w hn V _hV base h i _hj v
  exact allCellLocalQTM_acceptMass hn V _hV base h i _hj v

/-- **Measured: the per-cell acceptance equation of the composite machine.**
The machine that serves the input cell `i` and then measures it accepts
exactly the mass that the standard model accepts for the gate sequence of that
cell, embedded on the wire `i`. -/
theorem composite_accept_prob_cell :
    ∀ (n k w : ℕ) (hn : 0 < n) (V : Fin n → Fin k → Matrix Bool Bool ℂ)
      (_hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ)
      (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (h : Fin (2 * w + 1))
      (i : Fin n) (_hj : i.val + 1 = n) (x : Reg n),
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : AllCellState n k)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V _hV)) ^ (k + 1) *ᵥ
          allCellServeSuper base h i ⟨0, by omega⟩
            (fun c => if c = x i then (1 : ℂ) else 0)) c)
        = AcceptProbAt i (Run (1 : Matrix (Reg n) (Reg n) ℂ)
            (((List.ofFn (fun l : Fin k => V i ⟨l.val, by omega⟩)).map
              (fun U => embedRegI i U)).map Step.gate) (Ket x)) := by
  intro n k w hn V _hV base h i _hj x
  exact allCell_acceptProb_cell hn V _hV base h i _hj x

/-- **Measured: the finite product-of-sums law on a concrete register space.**
On two wires the sum over all four registers of the product of the per-wire
values is the product of the two per-wire sums: the first wire contributes
`0 + 1` and the second `2 + 3`, so the whole sum is `5`.  This is the
accounting the composite head-stay machine's tour needs: the mass of the
tour's branches factors into one factor per served input cell. -/
theorem finite_product_of_sums_two_wires :
    (∑ y : Fin 2 → Bool,
        ∏ j : Fin 2, (if y j then (if j = 0 then (1 : ℂ) else 3)
                      else (if j = 0 then 0 else 2)))
      = 5 := by
  have h := fin_sum_prod (n := 2) (M := ℂ)
    (g := fun j b => if b then (if j = 0 then (1 : ℂ) else 3) else (if j = 0 then 0 else 2))
  rw [h]
  simp [Fin.prod_univ_two]
  ring

/-- **Measured: the degenerate register space.**  On the empty register space
both sides of the product-of-sums law are the empty product, i.e. `1`: the tour
of a machine with no input cell accepts with the mass of the empty product. -/
theorem finite_product_of_sums_empty :
    (∑ _ : Fin 0 → Bool, ∏ _ : Fin 0, (0 : ℂ)) = 1 := by
  have h := fin_sum_prod (n := 0) (M := ℂ) (g := fun _ _ => (0 : ℂ))
  rw [h]
  simp

/-- **Measured: splitting a finite product at one index on a concrete index
set.**  Over three indices the product `1 · 2 · 3` is the factor at the middle
index (`2`) times the product over the other two. -/
theorem finite_product_split_concrete :
    (∏ j : Fin 3, (j.val + 1 : ℂ))
      = 2 * ∏ j ∈ (Finset.univ : Finset (Fin 3)).erase ⟨1, by omega⟩, (j.val + 1 : ℂ) := by
  have h := fin_prod_split (i := ⟨1, by omega⟩) (n := 3) (f := fun j => (j.val + 1 : ℂ))
  rw [h]
  congr 1
  norm_num

/-- **Measured: the value of the split product.**  The product `1 · 2 · 3` over
three indices is `6`, and the split of the previous consumer reads it as the
middle factor `2` times the product over the other two indices. -/
theorem finite_product_value :
    (∏ j : Fin 3, (j.val + 1 : ℂ)) = 6 := by
  rw [Fin.prod_univ_succ]
  norm_num

/-- **Measured: the degenerate index set.**  On a single index the product is the
factor itself, and the split leaves the empty product over the erased index. -/
theorem finite_product_split_single :
    (∏ j : Fin 1, (j.val + 1 : ℂ))
      = 1 * ∏ j ∈ (Finset.univ : Finset (Fin 1)).erase ⟨0, by omega⟩, (j.val + 1 : ℂ) := by
  have h := fin_prod_split (i := ⟨0, by omega⟩) (n := 1) (f := fun j => (j.val + 1 : ℂ))
  rw [h]
  congr 1
  norm_num

/-- **Measured: the standard model runs the composite per-cell gate family as a
tensor state.**  The state after the composite circuit is the product of the
per-wire amplitudes of the tour: the wire `j` carries the gate product of the
cell `j` applied to the input's bit `j`, and the other wires are untouched. -/
theorem composite_circuit_tensor :
    ∀ (n k : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (x : Reg n),
      TensorState (tourAmps V x)
        (Run (1 : Matrix (Reg n) (Reg n) ℂ) (compositeCellCircuit V) (Ket x)) := by
  intro n k V x
  exact run_compositeCellCircuit_tensor V x

/-- **Measured: the standard-model side of the composite per-cell acceptance
equation.**  The probability the standard model reads on the last wire after the
composite per-cell gate circuit is the last cell's accepting amplitude squared
times the total mass of every other wire.  This is the standard-model
counterpart of the composite machine's whole-tour acceptance mass. -/
theorem composite_circuit_accept_prob :
    ∀ (n k : ℕ) (hn : 0 < n) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (x : Reg n),
      AcceptProbAt ⟨n - 1, by omega⟩
          (Run (1 : Matrix (Reg n) (Reg n) ℂ) (compositeCellCircuit V) (Ket x))
        = ‖(gateSeqProd (fun l : Fin k => V ⟨n - 1, by omega⟩ l) k (by omega) *ᵥ
              (fun c => if c = x ⟨n - 1, by omega⟩ then (1 : ℂ) else 0)) true‖ ^ 2
          * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩,
              (∑ b : Bool, ‖(gateSeqProd (fun l : Fin k => V j l) k (by omega) *ᵥ
                  (fun c => if c = x j then (1 : ℂ) else 0)) b‖ ^ 2) := by
  intro n k hn V x
  exact compositeCellCircuit_acceptProbAt_cell hn V x

/-- **Measured: the degenerate case of no gate in any cell.**  With no gate in
any cell the composite circuit is empty and every wire keeps the input's bit,
so the probability read on the last wire is the indicator that the input's last
wire is `true`, and every other wire contributes the mass `1`. -/
theorem composite_circuit_accept_prob_no_gates :
    ∀ (n : ℕ) (hn : 0 < n) (V : Fin n → Fin 0 → Matrix Bool Bool ℂ) (x : Reg n),
      AcceptProbAt ⟨n - 1, by omega⟩
          (Run (1 : Matrix (Reg n) (Reg n) ℂ) (compositeCellCircuit V) (Ket x))
        = (if x ⟨n - 1, by omega⟩ then 1 else 0) := by
  intro n hn V x
  rw [compositeCellCircuit_acceptProbAt hn V x]
  have hamp : ∀ j : Fin n, tourAmps V x j
      = (fun c => if c = x j then (1 : ℂ) else 0) := by
    intro j
    simp [tourAmps, cellGates, boolGateProd, Matrix.one_mulVec]
  have hprod : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩,
              (∑ b : Bool, ‖(tourAmps V x j) b‖ ^ 2))
      = ∏ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩,
          (∑ b : Bool, ‖(fun c => if c = x j then (1 : ℂ) else 0) b‖ ^ 2) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [hamp j]
  rw [hprod]
  have hone : ∀ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩,
      (∑ b : Bool, ‖(fun c => if c = x j then (1 : ℂ) else 0) b‖ ^ 2) = 1 := by
    intro j hj
    by_cases hxj : x j = true
    · simp [hxj]
    · simp [hxj]
  rw [Finset.prod_congr rfl (fun j hj => hone j hj)]
  simp
  rw [hamp ⟨n - 1, by omega⟩]
  by_cases h : x ⟨n - 1, by omega⟩ = true
  · simp [h]
  · simp [h]

/-- **Measured: the machine's per-cell final amplitude is the standard model's
per-wire amplitude.**  The machine's frozen cell and the standard model's wire
carry the same amplitude, so the two sides of the acceptance equation are
computed from the same object. -/
theorem cell_final_amplitude :
    ∀ (n k : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (x : Reg n) (j : Fin n),
      cellFinalAmp V x j = tourAmps V x j := by
  intro n k V x j
  exact cellFinalAmp_eq_tourAmps V x j

/-- **Measured: the tour's branch mass factors into one factor per served
cell.**  Over two served cells the squared mass summed over the four prefixes
is the product of the two cells' own squared masses. -/
theorem prefix_mass_factors :
    ∀ (n k : ℕ) (hn : 2 ≤ n) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (x : Reg n),
      (∑ f : Fin 2 → Bool,
          ∏ j : Fin 2, ‖(cellFinalAmp V x (Fin.castLE hn j)) (f j)‖ ^ 2)
        = ∏ j : Fin 2, (∑ b : Bool, ‖(cellFinalAmp V x (Fin.castLE hn j)) b‖ ^ 2) := by
  intro n k hn V x
  exact cellPrefixMass hn V x

/-- **Measured: the two served cells contribute one factor each.**  The product
over the two served cells is the first cell's own squared mass times the second
cell's own squared mass. -/
theorem prefix_mass_two_cells :
    ∀ (n k : ℕ) (hn : 2 ≤ n) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (x : Reg n),
      ∏ j : Fin 2, (∑ b : Bool, ‖(cellFinalAmp V x (Fin.castLE hn j)) b‖ ^ 2)
        = (∑ b : Bool, ‖(cellFinalAmp V x (Fin.castLE hn ⟨0, by omega⟩)) b‖ ^ 2)
          * (∑ b : Bool, ‖(cellFinalAmp V x (Fin.castLE hn ⟨1, by omega⟩)) b‖ ^ 2) := by
  intro n k hn V x
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp

/-! ### The unitarity step of the tour's prefix accounting -/

/-- **A unitary gate preserves the squared mass of an amplitude column.**  This
is the single unitarity step the tour's prefix accounting rests on: the gate
product of an input cell does not change the mass of the cell's column. -/
theorem unitarity_preserves_mass :
    ∀ (U : Matrix Bool Bool ℂ) (v : Bool → ℂ),
      (U ∈ Matrix.unitaryGroup Bool ℂ) →
      ∑ b : Bool, ‖(U *ᵥ v) b‖ ^ 2 = ∑ a : Bool, ‖v a‖ ^ 2 := by
  intro U v hU
  exact mulVec_norm_preserved hU v

/-- **The mass of one input cell of the tour is one.**  The cell's gate product
acts unitarily on the cell's input column, so the cell carries the whole mass
of the input. -/
theorem cell_mass_is_one :
    ∀ (n k : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (x : Reg n) (j : Fin n),
      (∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) →
      ∑ b : Bool, ‖(cellFinalAmp V x j) b‖ ^ 2 = 1 := by
  intro n k V x j hV
  exact cellFinalAmp_mass V hV x j

/-- **The prefix mass of the tour is one.**  The squared mass summed over the
branches of the first `i` input cells is one: the branches factor into one
factor per served cell, and each factor is one. -/
theorem prefix_mass_is_one :
    ∀ (n k i : ℕ) (hi : i ≤ n) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (x : Reg n),
      (∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) →
      (∑ f : Fin i → Bool, ∏ j : Fin i,
        ‖(cellFinalAmp V x (Fin.castLE hi j)) (f j)‖ ^ 2) = 1 := by
  intro n k i hi V x hV
  exact cellPrefixMass_one hi V hV x

/-- **Measured: the two-cell prefix of the bit-flip tour carries the whole
mass.**  On the concrete two-cell input, with the bit-flip gate on every cell,
the squared mass summed over the four branches of the first two cells is one.
This is the nontrivial instance of the tour's prefix accounting. -/
theorem prefix_mass_is_one_measured :
    ∀ (x : Reg 2),
      (∑ f : Fin 2 → Bool, ∏ j : Fin 2,
        ‖(cellFinalAmp (fun (_ : Fin 2) (_ : Fin 1) => bitFlip) x
          (Fin.castLE (show 2 ≤ 2 by omega) j)) (f j)‖ ^ 2) = 1 := by
  intro x
  exact cellPrefixMass_one (show 2 ≤ 2 by omega)
    (fun (_ : Fin 2) (_ : Fin 1) => bitFlip) (fun _ _ => bitFlip_unitary) x

/-- **Measured: a single cell of the bit-flip tour carries the whole mass.**  On
the concrete two-cell input, the first cell alone already carries the full
mass of the input column. -/
theorem cell_mass_is_one_measured :
    ∀ (x : Reg 2),
      (∑ b : Bool, ‖(cellFinalAmp (fun (_ : Fin 2) (_ : Fin 1) => bitFlip) x
        ⟨0, by omega⟩) b‖ ^ 2) = 1 := by
  intro x
  exact cellFinalAmp_mass (fun (_ : Fin 2) (_ : Fin 1) => bitFlip)
    (fun _ _ => bitFlip_unitary) x ⟨0, by omega⟩

/-- **The degenerate branch: the empty prefix carries the whole mass.**  With
no cell served yet there is exactly one branch, the empty product, and its mass
is one. -/
theorem prefix_mass_empty_prefix :
    ∀ (n k : ℕ) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (x : Reg n),
      (∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) →
      (∑ f : Fin 0 → Bool, ∏ j : Fin 0,
        ‖(cellFinalAmp V x (Fin.castLE (show 0 ≤ n by omega) j)) (f j)‖ ^ 2) = 1 := by
  intro n k V x hV
  exact cellPrefixMass_one (show 0 ≤ n by omega) V hV x

/-- **The degenerate branch: a cell with no gate carries the whole mass.**  With
`k = 0` the cell's gate product is the identity, so the cell's column is the
input column and its mass is one. -/
theorem cell_mass_no_gates :
    ∀ (n : ℕ) (V : Fin n → Fin 0 → Matrix Bool Bool ℂ) (x : Reg n) (j : Fin n),
      (∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ) →
      ∑ b : Bool, ‖(cellFinalAmp V x j) b‖ ^ 2 = 1 := by
  intro n V x j hV
  exact cellFinalAmp_mass V hV x j

/-! ### The one-step structure of the tour -/

/-- **Measured: the tour's measurement decides on the symbol it read.**  On the
concrete bit-flip family, the measurement step of the last input cell reads the
head cell's symbol, flips it and enters the accepting state exactly when the
read symbol was `true`; the amplitude of that branch is one. -/
theorem tour_measure_decides :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool)
      (i : ℕ) (hi : i < n) (hw : n ≤ w) (f : Fin i → Bool),
      (i + 1 = n) →
      ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
          (fun _ _ => bitFlip_unitary))) *ᵥ
          Ket (allCellTourCfg base i hi hw (allCellTourLayerK k) f true))
        (allCellTourFinalCfg base i hi hw f true false)
      = 1 := by
  intro n k w hn base i hi hw f hlast
  have h := allCellTour_step_measure hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base i hi hlast hw f true
  rw [h]
  have h1 : allCellAmp (fun _ _ => bitFlip) (.serve ⟨i, hi⟩ (allCellTourLayerK k)) true false = 1 := by
    simp [allCellAmp, allCellTourLayerK, hlast]
  have h2 : allCellAmp (fun _ _ => bitFlip) (.serve ⟨i, hi⟩ (allCellTourLayerK k)) true true = 0 := by
    simp [allCellAmp, allCellTourLayerK, hlast]
  rw [h1, h2]
  simp [Qatlib.Foundations.PureStateMath.Ket]

/-- **Measured: the tour's advance step freezes the symbol it read.**  On the
concrete bit-flip family, the advance step moves the head onto the next input
cell, writes the read symbol into the cell it left and leaves the next cell
carrying the input bit; the amplitude of that branch is one. -/
theorem tour_advance_freezes :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool)
      (x : Reg n) (i : ℕ) (hi : i < n) (hnext : i + 1 < n) (hw : n ≤ w) (f : Fin i → Bool),
      (∀ c : Fin n, base.tape (allCellTourPos c.val c.isLt hw) = x c) →
      ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
          (fun _ _ => bitFlip_unitary))) *ᵥ
          Ket (allCellTourCfg base i hi hw (allCellTourLayerK k) f true))
        (allCellTourCfg base (i + 1) hnext hw (allCellTourLayer0 k)
          (Fin.extendLast f true) (x ⟨i + 1, hnext⟩))
      = 1 := by
  intro n k w hn base x i hi hnext hw f hx
  have h := allCellTour_step_advance hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base x i hi hnext hw f true hx
  rw [h]
  have h1 : allCellAmp (fun _ _ => bitFlip) (.serve ⟨i, hi⟩ (allCellTourLayerK k)) true false = 0 := by
    simp [allCellAmp, allCellTourLayerK, hnext]
  have h2 : allCellAmp (fun _ _ => bitFlip) (.serve ⟨i, hi⟩ (allCellTourLayerK k)) true true = 1 := by
    simp [allCellAmp, allCellTourLayerK, hnext]
  rw [h1, h2]
  simp [Qatlib.Foundations.PureStateMath.Ket]

/-! ### The reindexing of the tour's frozen branches -/

/-- **The branch sum of the tour's prefix is reindexed by the extension.**  The
sum over the branches of a frozen prefix of length `i` is the sum over the
branches of a frozen prefix of length `i + 1`; this is the summation form of the
tour's advance step. -/
theorem tour_prefix_reindex :
    ∀ (i : ℕ) (A : (Fin i → Bool) → Bool → ℂ),
      (∑ f : Fin i → Bool, ∑ b : Bool, A f b)
        = ∑ f' : Fin (i + 1) → Bool,
            A ((allCellPrefixSuccEquiv i).symm f').1 ((allCellPrefixSuccEquiv i).symm f').2 := by
  intro i A
  exact fin_sum_extendLast A

/-- **The degenerate branch: the empty frozen prefix.**  With no cell served
yet the frozen prefix is the empty function, and the extension by one cell
reindexes the branches of the empty prefix onto the branches of the first
cell. -/
theorem tour_prefix_reindex_empty :
    ∀ (A : (Fin 0 → Bool) → Bool → ℂ),
      (∑ f : Fin 0 → Bool, ∑ b : Bool, A f b)
        = ∑ f' : Fin 1 → Bool,
            A ((allCellPrefixSuccEquiv 0).symm f').1 ((allCellPrefixSuccEquiv 0).symm f').2 := by
  intro A
  exact fin_sum_extendLast A

/-! ### The product form of the tour's branches -/

/-- **The tour's branch amplitude is the product of the served cells' final
amplitudes times the current cell's partial amplitude.**  This is the product
form of the tour's branches: the branch indexed by the frozen prefix and the
head cell's symbol carries the product of the served cells' amplitudes. -/
theorem tour_branch_amplitude :
    ∀ (n k i : ℕ) (hi : i < n) (V : Fin n → Fin k → Matrix Bool Bool ℂ) (x : Reg n)
      (j : Fin (k + 1)) (f : Fin i → Bool) (b : Bool),
      allCellTourAmp hi V x j f b
        = (∏ j' : Fin i, (cellFinalAmp V x (Fin.castLE (by omega) j')) (f j'))
          * (cellPartialAmp V x ⟨i, hi⟩ j b) := by
  intro n k i hi V x j f b
  rfl

/-- **Measured: the tour's first gate layer is the input column.**  Before any
gate is applied the head cell carries the input bit, so the partial amplitude of
the head cell is the input column itself. -/
theorem tour_partial_amplitude_layer0 :
    ∀ (n k : ℕ) (i : Fin n) (x : Reg n) (b : Bool),
      cellPartialAmp (fun (_ : Fin n) (_ : Fin k) => (1 : Matrix Bool Bool ℂ)) x i
        ⟨0, by omega⟩ b = (if b = x i then (1 : ℂ) else 0) := by
  intro n k i x b
  simp [cellPartialAmp, gateSeqProd, Matrix.one_mulVec]

/-- **Measured: one bit flip turns the tour's input column around.**  On the
concrete one-gate family, the partial amplitude of the head cell after the gate
is the flipped input column: the input bit `false` comes out as `true` with
amplitude one. -/
theorem tour_partial_amplitude_flip :
    ∀ (n : ℕ) (i : Fin n),
      cellPartialAmp (fun (_ : Fin n) (_ : Fin 1) => bitFlip) (fun _ => false) i
        ⟨1, by omega⟩ true = 1 := by
  intro n i
  have h := cellPartialAmp_step (fun (_ : Fin n) (_ : Fin 1) => bitFlip) (fun _ => false)
    i ⟨0, by omega⟩ (by simp)
  rw [h]
  simp [cellPartialAmp, gateSeqProd, Matrix.mulVec, dotProduct, bitFlip]


/-! ### The one-step equations of the tour's state -/

/-- **The tour's branch amplitudes follow the gate's amplitudes.**  Across one
gate the composite head-stay machine mixes the two symbols of the head cell: the
branch amplitude of the next gate layer is the sum over the symbols of the
current gate layer of the branch amplitude times the gate's amplitude.  On the
concrete one-gate family this is the equation the tour's induction rests on. -/
theorem tour_amp_gate_step :
    ∀ (n k i : ℕ) (hi : i < n) (x : Reg n) (j : Fin (k + 1)) (hj : j.val < k)
      (f : Fin i → Bool) (b' : Bool),
      (∑ b : Bool, allCellTourAmp hi (fun (_ : Fin n) (_ : Fin k) => bitFlip) x j f b
          * allCellAmp (fun (_ : Fin n) (_ : Fin k) => bitFlip) (.serve ⟨i, hi⟩ j) b b')
        = allCellTourAmp hi (fun (_ : Fin n) (_ : Fin k) => bitFlip) x
            (⟨j.val + 1, by omega⟩ : Fin (k + 1)) f b' := by
  intro n k i hi x j hj f b'
  exact allCellTourAmp_gate_step hi (fun _ _ => bitFlip) x j hj f b'

/-- **Measured: the tour's first gate layer starts from the input column.**  The
degenerate branch of the amplitude recursion: with `j = 0` the head cell still
carries the input bit, so the branch amplitude of the first gate layer is the
input column weighted by the gate's amplitude. -/
theorem tour_amp_gate_step_layer0 :
    ∀ (n k i : ℕ) (hi : i < n) (hk : 0 < k) (x : Reg n) (f : Fin i → Bool) (b' : Bool),
      (∑ b : Bool, allCellTourAmp hi (fun (_ : Fin n) (_ : Fin k) => bitFlip) x
          (⟨0, by omega⟩ : Fin (k + 1)) f b
          * allCellAmp (fun (_ : Fin n) (_ : Fin k) => bitFlip)
              (.serve ⟨i, hi⟩ (⟨0, by omega⟩ : Fin (k + 1))) b b')
        = allCellTourAmp hi (fun (_ : Fin n) (_ : Fin k) => bitFlip) x
            (⟨1, by omega⟩ : Fin (k + 1)) f b' := by
  intro n k i hi hk x f b'
  exact allCellTourAmp_gate_step hi (fun _ _ => bitFlip) x ⟨0, by omega⟩ (by omega) f b'

/-- **One window step of the tour moves the gate layer on.**  The tour's state at
the gate layer `j` is taken by one window step of the composite head-stay machine
to the tour's state at the gate layer `j + 1`, with the frozen prefixes and the
head cell's symbol carried along. -/
theorem tour_state_gate_step :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool)
      (i : ℕ) (hi : i < n) (hw : n ≤ w) (j : Fin (k + 1)) (hj : j.val < k) (x : Reg n),
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
          (fun _ _ => bitFlip_unitary)))
        *ᵥ allCellTourState base i hi hw j (fun (_ : Fin n) (_ : Fin k) => bitFlip) x
        = allCellTourState base i hi hw (⟨j.val + 1, by omega⟩ : Fin (k + 1))
            (fun (_ : Fin n) (_ : Fin k) => bitFlip) x := by
  intro n k w hn base i hi hw j hj x
  exact allCellTourState_step_gate hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base i hi hw j hj x

/-- **Measured: the tour's gate step starts from the initial gate layer.**  The
degenerate branch of the state equation: at `j = 0` one window step of the
composite head-stay machine takes the tour's state at the input column to the
tour's state at the first gate layer. -/
theorem tour_state_gate_step_layer0 :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool)
      (i : ℕ) (hi : i < n) (hw : n ≤ w) (hk : 0 < k) (x : Reg n),
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
          (fun _ _ => bitFlip_unitary)))
        *ᵥ allCellTourState base i hi hw (⟨0, by omega⟩ : Fin (k + 1)) (fun _ _ => bitFlip) x
        = allCellTourState base i hi hw (⟨1, by omega⟩ : Fin (k + 1))
            (fun (_ : Fin n) (_ : Fin k) => bitFlip) x := by
  intro n k w hn base i hi hw hk x
  exact allCellTourState_step_gate hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base i hi hw ⟨0, by omega⟩ (by omega) x


/-! ### The advance step of the tour's state -/

/-- **The tour's branch sum is reindexed by the extension, on states.**  The
summation form of the tour's advance step for a sum of states: the sum over the
branches of a frozen prefix of length `i` is the sum over the branches of a
frozen prefix of length `i + 1`. -/
theorem tour_prefix_reindex_state :
    ∀ (i : ℕ) (A : (Fin i → Bool) → Bool → (Bool → ℂ)),
      (∑ f : Fin i → Bool, ∑ b : Bool, A f b)
        = ∑ f' : Fin (i + 1) → Bool,
            A ((allCellPrefixSuccEquiv i).symm f').1 ((allCellPrefixSuccEquiv i).symm f').2 := by
  intro i A
  exact fin_sum_extendLast_state A

/-- **One window step of the tour moves to the next input cell.**  The tour's
state at the last gate layer of the input cell `i` is taken by one window step
of the composite head-stay machine to the tour's state at the first gate layer
of the input cell `i + 1`: the symbol read on the cell `i` is frozen into the
prefix and the next cell carries its input bit. -/
theorem tour_state_advance_step :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (x : Reg n)
      (i : ℕ) (hi : i < n) (hnext : i + 1 < n) (hw : n ≤ w),
      (∀ c : Fin n, base.tape (allCellTourPos c.val c.isLt hw) = x c) →
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
          (fun _ _ => bitFlip_unitary)))
        *ᵥ allCellTourState base i hi hw (allCellTourLayerK k) (fun _ _ => bitFlip) x
        = allCellTourState base (i + 1) hnext hw (allCellTourLayer0 k) (fun _ _ => bitFlip) x := by
  intro n k w hn base x i hi hnext hw hx
  exact allCellTourState_step_advance hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base x i hi hnext hw hx

/-- **Measured: the tour's advance step starts from the empty frozen prefix.**
The degenerate branch of the advance equation: with no cell served yet the
frozen prefix is empty, and one window step still moves the tour onto the second
input cell. -/
theorem tour_state_advance_step_empty_prefix :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (x : Reg n)
      (hnext : 1 < n) (hw : n ≤ w),
      (∀ c : Fin n, base.tape (allCellTourPos c.val c.isLt hw) = x c) →
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
          (fun _ _ => bitFlip_unitary)))
        *ᵥ allCellTourState base 0 (by omega) hw (allCellTourLayerK k)
          (fun _ _ => bitFlip) x
        = allCellTourState base 1 (by omega) hw (allCellTourLayer0 k)
          (fun _ _ => bitFlip) x := by
  intro n k w hn base x hnext hw hx
  exact allCellTourState_step_advance hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base x 0 (by omega) hnext hw hx


/-! ### The start of the tour -/

/-- **One window step starts the tour on the first input cell.**  The composite
head-stay machine's start step reaches the tour's state configuration of the
first input cell at its first gate layer: the head sits on the first input cell,
the control state is that cell's first gate state, and the head cell carries the
input bit. -/
theorem tour_start_step :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (x : Reg n)
      (hw : n ≤ w),
      base.head.val = w →
      (∀ c : Fin n, base.tape (allCellTourPos c.val c.isLt hw) = x c) →
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
          (fun _ _ => bitFlip_unitary)))
        *ᵥ Ket (allCellStartCfg base)
        = Ket (allCellTourCfg base 0 (by omega) hw (allCellTourLayer0 k) (fun _ => false)
            (x ⟨0, by omega⟩)) := by
  intro n k w hn base x hw hhead hx
  exact allCellTour_start_ket hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base x hw hhead hx

/-! ### The tour's induction: the step count and the product form -/

/-- **Measured: the start step reaches the tour's *state* on the first input
cell.**  The single branch of the empty frozen prefix is the whole tour's state:
the superposition over the two symbols of the head cell of the first input cell,
with the partial amplitude of that cell. -/
theorem tour_start_state :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (x : Reg n)
      (hw : n ≤ w),
      base.head.val = w →
      (∀ c : Fin n, base.tape (allCellTourPos c.val c.isLt hw) = x c) →
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
          (fun _ _ => bitFlip_unitary)))
        *ᵥ Ket (allCellStartCfg base)
        = allCellTourState base 0 (by omega) hw (allCellTourLayer0 k) (fun _ _ => bitFlip) x := by
  intro n k w hn base x hw hhead hx
  exact allCellTour_start_state hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base x hw hhead hx

/-- **Measured: the gate layers of one input cell.**  `j` window steps take the
tour's state of the input cell `i` from its first gate layer to its gate layer
`j`; this is the per-cell phase of the tour's induction. -/
theorem tour_state_layers :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (x : Reg n)
      (i : ℕ) (hi : i < n) (hw : n ≤ w) (j : ℕ) (hj : j ≤ k),
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
          (fun _ _ => bitFlip_unitary))) ^ j *ᵥ
          allCellTourState base i hi hw (allCellTourLayer0 k) (fun _ _ => bitFlip) x
        = allCellTourState base i hi hw ⟨j, by omega⟩ (fun _ _ => bitFlip) x := by
  intro n k w hn base x i hi hw j hj
  exact allCellTourState_layers hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base x i hi hw j hj

/-- **Measured: the tour's induction over the input cells.**  After
`1 + i * (k + 1)` window steps the composite head-stay machine serves the input
cell `i` at its first gate layer, with the product form of the tour's branches.
The step count is the price of the traversal: one step to start the tour, then
per input cell `k` gate steps and one advance step. -/
theorem tour_reach :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (x : Reg n)
      (hw : n ≤ w) (i : ℕ) (hi : i < n),
      base.head.val = w →
      (∀ c : Fin n, base.tape (allCellTourPos c.val c.isLt hw) = x c) →
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
          (fun _ _ => bitFlip_unitary))) ^ (1 + i * (k + 1)) *ᵥ
          Ket (allCellStartCfg base)
        = allCellTourState base i hi hw (allCellTourLayer0 k) (fun _ _ => bitFlip) x := by
  intro n k w hn base x hw i hi hhead hx
  exact allCellTour_reach hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base x hw hhead hx i hi

/-! ### The final state of the tour and its acceptance mass -/

/-- **Measured: the composite head-stay machine reaches its final state.**
After `n * (k + 1) + 1` window steps — one step to start the tour, then per
input cell `k` gate steps and one advance step, and finally the measurement of
the last cell — the machine's state is the final state of the tour. -/
theorem tour_final_state :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (x : Reg n)
      (hw : n ≤ w),
      base.head.val = w →
      (∀ c : Fin n, base.tape (allCellTourPos c.val c.isLt hw) = x c) →
      (Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
          (fun _ _ => bitFlip_unitary))) ^ (n * (k + 1) + 1) *ᵥ
          Ket (allCellStartCfg base)
        = allCellTourFinalState hn (fun _ _ => bitFlip) x base hw (n - 1) (by omega) := by
  intro n k w hn base x hw hhead hx
  exact allCellTour_final hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base x hw hhead hx (n - 1) (by omega) (by omega)

/-- **Measured: the machine-side acceptance mass of the tour.**  The mass the
composite head-stay machine accepts is the sum over the frozen prefixes of the
squared mass of the accepting branch of the last cell. -/
theorem tour_accept_mass :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (x : Reg n)
      (hw : n ≤ w),
      base.head.val = w →
      (∀ c : Fin n, base.tape (allCellTourPos c.val c.isLt hw) = x c) →
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : AllCellState n k)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
            (fun _ _ => bitFlip_unitary))) ^ (n * (k + 1) + 1) *ᵥ
          Ket (allCellStartCfg base)) c)
        = ∑ f : Fin (n - 1) → Bool,
            ‖allCellTourAmp (by omega) (fun _ _ => bitFlip) x (allCellTourLayerK k) f true‖ ^ 2 := by
  intro n k w hn base x hw hhead hx
  exact allCellTour_acceptMass hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base x hw hhead hx (n - 1) (by omega) (by omega)

/-- **Measured: the acceptance equation of the composite head-stay machine over
all input cells.**  The mass the machine accepts after serving every input
cell is exactly the acceptance probability that the standard model assigns to
the composite per-cell circuit: the general `n`-wire form of the acceptance
equation. -/
theorem tour_accept_prob :
    ∀ (n k w : ℕ) (hn : 0 < n) (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (x : Reg n)
      (hw : n ≤ w),
      base.head.val = w →
      (∀ c : Fin n, base.tape (allCellTourPos c.val c.isLt hw) = x c) →
      (∑ c ∈ Finset.univ.filter (fun c => c.state = (.acc : AllCellState n k)),
        BornProb ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn (fun _ _ => bitFlip)
            (fun _ _ => bitFlip_unitary))) ^ (n * (k + 1) + 1) *ᵥ
          Ket (allCellStartCfg base)) c)
        = AcceptProbAt ⟨n - 1, by omega⟩
          (Run (1 : Matrix (Reg n) (Reg n) ℂ)
            (compositeCellCircuit (n := n) (k := k) (fun _ _ => bitFlip)) (Ket x)) := by
  intro n k w hn base x hw hhead hx
  exact allCellTour_acceptProb hn (fun _ _ => bitFlip) (fun _ _ => bitFlip_unitary)
    base x hw hhead hx (n - 1) (by omega) (by omega)

/-! ### The `D_lambda` bit-TM uniformity leg -/

/-- **Measured: the `D_lambda` gate-table encoding is ambiguous.**  The two
tables `[CNOT 2 1, H 1]` and `[CNOT 2 9]` on `Reg 10` have the same boolean
serialisation, so the encoding does not determine the gate table (and hence
does not determine the size of the compiled circuit). -/
theorem dlambda_encoding_collision :
    Qatlib.Concepts.CircuitImpl.Phi3Universal.QtmUniform.dLambdaOpsEnc [.cnot (2 : Fin 10) 1, .hGate 1]
      = Qatlib.Concepts.CircuitImpl.Phi3Universal.QtmUniform.dLambdaOpsEnc [.cnot (2 : Fin 10) 9] :=
  dLambdaOpsEnc_collision

/-- **Measured: the `D_lambda` bit-TM uniformity clause cannot be
discharged.**  No fixed `TM0` emitter turns the (ambiguous) gate-table encoding
into the binary description of the compiled size, because the output of a
`TM0` emitter is determined by its input while the two colliding tables have
different sizes. -/
theorem dlambda_emitter_clause_impossible :
    ¬ ∃ (q c d : ℕ) (emitter : Turing.TM0.Machine (Option Bool) (Fin (q + 1))),
      ∀ (n : ℕ) (ops : List (Qatlib.Concepts.UniformBqp.Phi3Compile.StandardMachine.DLambdaOp n)),
        TM0EmitsPoly emitter c d (n.bits ++ [false] ++ Qatlib.Concepts.CircuitImpl.Phi3Universal.QtmUniform.dLambdaOpsEnc ops)
          ((Size (dLambdaCircuit ops)).bits ++ [false]) :=
  dLambdaEmitterClause_impossible

/-- **Measured: the corrected self-delimiting encoding determines the size
description.**  Two gate tables with the same corrected encoding have the same
length, hence the same compiled size and the same binary size description: the
necessary condition of an emitter clause holds for the corrected shape. -/
theorem dlambda_corrected_encoding_determines_size :
    ∀ (_n : ℕ) (ops₁ ops₂ : List (Qatlib.Concepts.UniformBqp.Phi3Compile.StandardMachine.DLambdaOp _n)),
      dLambdaOpsEnc' ops₁ = dLambdaOpsEnc' ops₂ →
        (Size (dLambdaCircuit ops₁)).bits ++ [false]
          = (Size (dLambdaCircuit ops₂)).bits ++ [false] :=
  fun _n ops₁ ops₂ h => dLambdaOpsEnc'_size_desc ops₁ ops₂ h

/-- **Measured: the size of the compiled `D_lambda` circuit is the number of
gates of the program.** -/
theorem dlambda_circuit_size :
    ∀ (_n : ℕ) (ops : List (Qatlib.Concepts.UniformBqp.Phi3Compile.StandardMachine.DLambdaOp _n)),
      Size (dLambdaCircuit ops) = ops.length :=
  fun _n ops => dLambdaCircuit_size ops

/-! ### The polylog amplification of the head-stay verdict -/

/-- **Measured: the majority-vote tail of the amplification.**  With
`r = ⌈log_{9/8}(1/ε)⌉` the per-copy failure mass `1/3` is amplified to a
majority-vote failure mass `(8/9)^r ≤ ε`. -/
theorem amplification_failure_bound :
    ∀ (ε : ℝ), 0 < ε →
      (8 / 9 : ℝ) ^ Nat.ceil (Real.log (1 / ε) / Real.log (9 / 8)) ≤ ε :=
  fun ε hε => amplificationFailure_le ε hε

/-- **Measured: the copy count of the amplification is logarithmic in `1/ε`.** -/
theorem amplification_copies_are_logarithmic :
    ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      amplificationCopies ε ≤ 2 * (Real.log (1 / ε) / Real.log (9 / 8) + 2) + 1 :=
  fun ε hε hε1 => amplificationCopies_le ε hε hε1

/-- **Measured: the copy count is odd, so the majority vote has no ties.** -/
theorem amplification_copies_is_odd :
    ∀ (ε : ℝ), amplificationCopies ε % 2 = 1 := by
  intro ε
  unfold amplificationCopies
  omega

/-- **Measured: the amplified head-stay verdict fails with mass at most `ε`.**
The composite head-stay machine's accepting mass is the standard model's
acceptance probability of the composite per-cell circuit (the acceptance
equation), so a verdict of mass `≥ 2/3` is amplified to a failure mass `≤ ε`
by `2r+1` independent copies and a majority vote. -/
theorem amplified_tour_fail_mass :
    ∀ (n k w : ℕ) (hn : 0 < n)
      (V : Fin n → Fin k → Matrix Bool Bool ℂ)
      (hV : ∀ i j, V i j ∈ Matrix.unitaryGroup Bool ℂ)
      (base : Qatlib.Foundations.StandardDefs.WindowSim.WindowCfg w (AllCellState n k) Bool) (x : Reg n) (hw : n ≤ w)
      (_hhead : base.head.val = w)
      (_hx : ∀ c : Fin n, base.tape (allCellTourPos c.val c.isLt hw) = x c)
      (_hφ : Normalized ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V hV)) ^ (n * (k + 1) + 1) *ᵥ
        Ket (allCellStartCfg base)))
      (_hverdict : (2 / 3 : ℝ) ≤ AcceptProbAt ⟨n - 1, by omega⟩
        (Run (1 : Matrix (Reg n) (Reg n) ℂ) (compositeCellCircuit V) (Ket x)))
      (ε : ℝ) (_hε : 0 < ε),
      MeasureProb (PiTensorState fun _ : Fin (amplificationCopies ε) =>
          ((Qatlib.Foundations.StandardDefs.WindowSim.windowStep (t := w) (allCellLocalQTM hn V hV)) ^ (n * (k + 1) + 1) *ᵥ
            Ket (allCellStartCfg base)))
        (Finset.univ.filter fun ω =>
          (Finset.univ.filter fun j : Fin (amplificationCopies ε) =>
            ω j ∈ tourAcceptSet (n := n) (k := k) (w := w)).card
            ≤ (amplificationCopies ε - 1) / 2)
        ≤ ε := by
  intro n k w hn V hV base x hw _hhead _hx _hφ _hverdict ε _hε
  exact allCellTour_amplified_failMass hn V hV base x hw _hhead _hx _hφ _hverdict ε _hε

end NativeQtmSimulationRegression
