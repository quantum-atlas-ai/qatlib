/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.UniformBqp.Phi3Compile.NativeUniformEmitterCodec
public import QatlibTests.StandardModelMachineRegression

@[expose] public section

open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.UniformBqp.Phi3Compile
open Qatlib.Concepts.UniformBqp.Phi3Compile.StandardMachine
open Qatlib.Concepts.CircuitImpl.Phi3Universal

/-!
Strict consumers of the native uniform emitter codec.

The consumers below exercise the *actual* statements of the new layer:

* the frozen collision pair `(1, 21)` / `(5, 5)` is ambiguous under the frozen
  encoding and separated under the self-delimiting pair code;
* the parse round-trip on concrete numbers;
* the real `TM0` parser machine: its emitter contract on a pair code, and the
  output uniqueness forced by `TM0EmitsPoly_output_unique`;
* description functions are determined by the self-delimiting code;
* the Φ₃ cell table of a concrete general native machine transports to the same
  code with its gate description.

The axiom audits below are the strict gate of this regression.
-/

set_option autoImplicit false

open Matrix

namespace Tests.NativeMachineInputsRegression

/-! ### Axiom audits -/

#print axioms selfCodeWord_injective
#print axioms natSelfCode_injective
#print axioms pairSelfCode_injective
#print axioms pairParse_pairSelfCode
#print axioms parser_run
#print axioms parser_emits
#print axioms parser_emits_pair
#print axioms frozenCollisionPair_separated
#print axioms desc_determined_by_code
#print axioms natSelfCodesCode_injective
#print axioms phi3SkeletonCode_determined
#print axioms generalPhi3_cellTable_gateDesc
#print axioms native_machine_codec_emitter_and_window_simulation

/-! ### The frozen collision pair is separated by the self-delimiting code -/

/-- The frozen encoding identifies `(1, 21)` and `(5, 5)`. -/
example : (1 : ℕ).bits ++ [false] ++ (21 : ℕ).bits
    = (5 : ℕ).bits ++ [false] ++ (5 : ℕ).bits :=
  emitterEncoding_ambiguous

/-- The self-delimiting pair code separates exactly this pair. -/
example : pairSelfCode 1 21 ≠ pairSelfCode 5 5 :=
  frozenCollisionPair_separated

/-! ### Parse round-trip on concrete numbers -/

example : parseSelfCodeWord (natSelfCode 21) = some ((21 : ℕ).bits, []) := by
  have h := parseSelfCodeWord_selfCodeWord (21 : ℕ).bits []
  simpa [natSelfCode] using h

example : pairParse (pairSelfCode 7 3) = some (((7 : ℕ).bits, (3 : ℕ).bits), []) := by
  rw [pairParse_pairSelfCode]

/-- A code word carries its own length: `2·|bits| + 1` cells. -/
example : (natSelfCode 21).length = 11 := rfl

/-- Decoding the bits of a concrete number round-trips. -/
example : bitsToNat ((21 : ℕ).bits) = 21 := rfl

/-! ### The real `TM0` parser machine -/

/-- On a pair code the machine consumes the first component within the stated
polynomial budget and emits the terminator plus the second component code. -/
example : TM0EmitsPoly selfCodeParserMachine 2 1 (pairSelfCode 2 3)
    (true :: natSelfCode 3) :=
  parser_emits_pair 2 3

/-- On a single complete code word the machine emits just the terminator. -/
example : TM0EmitsPoly selfCodeParserMachine 2 1 (natSelfCode 5) [true] := by
  have h : natSelfCode 5 = selfCodeWord ((5 : ℕ).bits) ++ [] := by
    rw [List.append_nil]
    rfl
  rw [h]
  exact parser_emits _ []

/-- Output uniqueness on the pair code: any emitted word coincides with the
machine's canonical emission. -/
example : ∀ out : List Bool,
    TM0EmitsPoly selfCodeParserMachine 2 1 (pairSelfCode 2 3) out →
      out = true :: natSelfCode 3 :=
  fun _out h => (TM0EmitsPoly_output_unique selfCodeParserMachine (parser_emits_pair 2 3) h).symm

/-! ### Descriptions are determined by the code -/

/-- A concrete description function (the self-delimiting code of `n * t`)
is constant on equal codes. -/
example (n t n' t' : ℕ) (h : pairSelfCode n t = pairSelfCode n' t') :
    natSelfCode (n * t) = natSelfCode (n' * t') :=
  desc_determined_by_code (fun n t => natSelfCode (n * t)) n t n' t' h

/-! ### The skeleton description code excludes the `dLambdaOpsEnc` collision -/

/-- The `dLambdaOpsEnc` collision shape — two tables of different lengths with one
serialisation — cannot recur here: the natural-number list code is injective, so
the colliding index sequences `[2, 1]` and `[9]` get different codes. -/
example : natSelfCodesCode [2, 1] ≠ natSelfCodesCode [9] := by
  intro h
  have h2 := natSelfCodesCode_injective h
  simp at h2

/-- The list code round-trips through the deterministic whole-list decode. -/
example : natListSelfParse (natSelfCodesCode [5, 0, 3]) = some ([5, 0, 3], []) := by
  have h := natListSelfParse_natSelfCodesCode [5, 0, 3] []
  simpa using h

/-! ### The Φ₃ cell table transports to the same code on a concrete machine -/

/-- The concrete right-shift machine of the infrastructure regression carries a Φ₃
cell table at `(n, t) = (3, 2)` whose gate description is the self-delimiting code
of its gate count. -/
theorem shiftMachine_cellTable_selfCoded :
    ∃ gs : List (Phi3Gate (generalRegisterWidth (Fin 1) (Fin 1) 3 2)),
      GateCount (phi3Compile gs) = gs.length ∧
      gateDescWord gs = natSelfCode gs.length := by
  obtain ⟨-, -, -, -, -, hcell⟩ :=
    native_machine_codec_emitter_and_window_simulation (Q := Fin 1) (A := Fin 1) StandardModelMachineRegression.shiftMachine
  obtain ⟨gs, hcount, hdesc, -, -⟩ := hcell 3 2 (by omega) (by omega)
  exact ⟨gs, hcount, hdesc⟩

#print axioms shiftMachine_cellTable_selfCoded

end Tests.NativeMachineInputsRegression
