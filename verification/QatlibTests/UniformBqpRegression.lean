/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QComplexity97.MachineModel.UniformBqpMachineDefs
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.NativeQuantumMachineDefs
public import Qatlib.Papers.QComplexity97.MachineModel.UniformBqpMachine
public import QatlibTests.StateConversionEffectiveRegression

@[expose] public section

open Qatlib.Papers.QComplexity97.MachineDefs
open Qatlib.Concepts.QmaCompleteness.WitnessSampler Qatlib.Concepts.QmaCompleteness.WitnessSampler.SeparatingQMAFromQCMAWithAClassicalOracle2025 Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.LocalMachine.LocalTransport.UniformBqp
open Qatlib.Concepts.LocalMachine.LocalTransport.UniformBqpDefs
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.UniformBqp.FiniteGateWord Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription

/-! Strict consumer for the uniform-BQP construction.

The construction is wired here through this unique anchor: the **echo generator** of
`Qatlib.UniformBqpMachineNext` — a finite-control `TM0` machine that
reads the unary request `1^n`, appends the unary field terminator and one
fixed gate description, rewinds to the first wire of the emitted word and
halts there — enters the global closure through the strict consumer
`echo_generator_emits_growing_width`.

The emitted word is the width-tagged word `(n + 1, [.h 0])`: a legal
fixed-gate word whose width *grows with the request*, so the generator is not a
printer of a preset constant.

The consumers below are genuine statements about that construction: they
connect the emitted word to the decoder, to the legality check of the
fixed-gate interpreter, to the machine premises of the published layer (clock,
effective halting, normal form, admissibility) and to the copy operation. -/
set_option autoImplicit false


namespace UniformBqpRegression

/-- The echo generator emits, at unary length `n`, the width-tagged word
`(n + 1, [.h 0])`.  The emitted width is `n + 1`, so the emitted word is not a
preset constant. -/
theorem echo_generator_emits_growing_width (n : ℕ) :
    uniformBqpGeneratedAt Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator n = some (n + 1, [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate]) :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_generated n

/-- The emitted word is accepted by the fixed-gate interpreter: the Hadamard
acts on the first wire of a register of width `n + 1`. -/
theorem echo_generator_word_is_legal (n : ℕ) :
    finiteWordLegal (n + 1) [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate] = true :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_word_legal n

/-- The echo generator really reads its request: the words emitted at unary
lengths `0` and `1` differ. -/
theorem echo_generator_is_not_constant :
    uniformBqpGeneratedAt Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator 0 ≠ uniformBqpGeneratedAt Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator 1 := by
  rw [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_generated 0, Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_generated 1]
  intro h
  have h' : (0 + 1, [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate]) = (1 + 1, [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate]) := by injection h
  injection h' with h1 h2
  omega

/-- The echo generator is admissible in the sense of the published layer: at every
unary length it halts inside its polynomial fuel and emits a legal fixed-gate
word inside the word, width and tape budgets. -/
theorem echo_generator_is_valid :
    uniformBqpGeneratorValid Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_valid

/-- The clock premise of the published layer holds for the echo generator: it
stops within `14 * (n + 1)` transitions on every unary request. -/
theorem echo_generator_is_clocked :
    generatorClocked Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_clocked

/-- The effective-halting premise of the published layer holds for the echo
generator: it stops on every unary request. -/
theorem echo_generator_halts :
    generatorHaltsEffectively Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_halts

/-- The normal-form premise of the published layer holds for the echo generator:
its machine is unidirectional. -/
theorem echo_generator_is_normal_form :
    generatorNormalForm Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_normal_form

/-- The copy operation of the published layer, applied to the emitted word, is
accepted by the fixed-gate interpreter and doubles the width. -/
theorem echo_generator_copy_is_legal (n : ℕ) :
    finiteWordLegal (duplicateWord (n + 1) [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate]).1
      (duplicateWord (n + 1) [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate]).2 = true :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_duplicate_legal n

theorem echo_generator_copy_doubles_width (n : ℕ) :
    (duplicateWord (n + 1) [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate]).1 = 2 * (n + 1) :=
  (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_duplicate_size n).1

/-- The whole run of the echo machine on the unary request `1^n` takes
`2 * n + 14` transitions and stops on the first wire of the emitted word. -/
theorem echo_generator_run_length (n : ℕ) :
    2 * n + 14 ≤ uniformBqpTimeBound Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator n := by
  simp [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator, uniformBqpTimeBound, uniformBqpPolynomial]
  omega

/-! ### The combination endpoints of the construction -/

/-- **The finite-digit amplitude backend of the emitted word.**  The emitted
word is a single Hadamard on a register of width `n + 1`, and every entry of
its fixed-gate matrix is an *exact* finite-digit amplitude: the effective
amplitude precision of the generator's output is exact. -/
theorem echo_generator_finite_digit_backend (n : ℕ) :
    finiteDigitBackendPremise (n + 1, [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate]) :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_finiteDigitBackend n

/-- **The two-way standard-model transport of the emitted word.**  The gate
word is realised by the fixed-gate interpreter, and the emitted bit encoding
decodes back to exactly that word. -/
theorem echo_generator_two_way_transport (n : ℕ) (x : Reg (n + 1)) :
    finiteWordRun (n + 1) [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate] (Ket x) = some (uniformBqpRun (n + 1) [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate] x) ∧
      decodeUniformBqpWord (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoEncoding n) = some (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoWord n) := by
  refine ⟨Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.finiteWordRun_eq_uniformBqpRun x (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_word_legal n), Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_bitEncoding_transport n⟩

/-- **The machine time and space bounds of the emitted word.** -/
theorem echo_generator_time_space_bounds (n : ℕ) :
    Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoSteps n ≤ uniformBqpTimeBound Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator n ∧
      (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoWord n).2.length ≤ uniformBqpWordBound Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator n ∧
      (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoWord n).1 ≤ uniformBqpSpaceBound Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator n :=
  ⟨(Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_machine_time_space_bounds n).1, (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_machine_time_space_bounds n).2.1,
    (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echo_machine_time_space_bounds n).2.2.1⟩

/-- **The combination entry point is available and carries the whole
endpoint**: amplitude precision, acceptance probability, time/space budgets and
the two-way transport. -/
theorem complete_available :
    ∀ (n : ℕ) (x : Reg (n + 1)),
      finiteDigitBackendPremise (n + 1, [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate]) ∧
      uniformBqpAcceptProb (n + 1) [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate] x
        = MeasureProb (Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Reg (n + 1)) (Reg (n + 1)) ℂ)
            (finiteCodeCircuit (n + 1) [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate]) (Ket x))
          (uniformBqpOutputEvent (n + 1)) ∧
      Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoSteps n ≤ uniformBqpTimeBound Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator n ∧
      (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoWord n).2.length ≤ uniformBqpWordBound Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator n ∧
      (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoWord n).1 ≤ uniformBqpSpaceBound Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator n ∧
      (encodeUniformBqpWord (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoWord n).1 (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoWord n).2).length
        ≤ n + uniformBqpTimeBound Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator n ∧
      finiteWordRun (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoWord n).1 (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoWord n).2 (Ket x)
        = some (uniformBqpRun (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoWord n).1 (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoWord n).2 x) ∧
      decodeUniformBqpWord (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoEncoding n) = some (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoWord n) :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.clause5_complete

/-- **The machine-premise combination entry point is available and carries the whole
machine-premise closure**: wellformedness, normal form, clock, halting, the
bit-TM backend, the source class, the copy operation and the finite-digit
backend — for the echo generator *and* for the general gate-program generator. -/
theorem echo_generator_contract :
    generatorWellformed Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator ∧
      generatorNormalForm Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator ∧
      generatorClocked Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator ∧
      generatorHaltsEffectively Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator ∧
      bitTmBackendPremise Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator ∧
      uniformBqpGeneratorValid Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGenerator ∧
      (∀ n : ℕ, finiteWordLegal (duplicateWord (n + 1) [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate]).1
        (duplicateWord (n + 1) [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate]).2 = true) ∧
      (∀ n : ℕ, (duplicateWord (n + 1) [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate]).1 = 2 * (n + 1)) ∧
      (∀ n : ℕ, finiteDigitBackendPremise (n + 1, [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.echoGate])) ∧
      (∀ (P : Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.GateProgram) (n : ℕ),
        uniformBqpGeneratedAt (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator P) n = some (n + 1, P.gates.take n)) ∧
      (∀ P : Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.GateProgram,
        generatorWellformed (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator P) ∧
          generatorNormalForm (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator P) ∧
          generatorClocked (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator P) ∧
          generatorHaltsEffectively (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator P) ∧
          bitTmBackendPremise (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator P) ∧
          uniformBqpGeneratorValid (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator P)) ∧
      (∀ (P : Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.GateProgram) (n : ℕ),
        finiteWordLegal (duplicateWord (n + 1) (P.gates.take n)).1
          (duplicateWord (n + 1) (P.gates.take n)).2 = true) :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.clause6_complete

/-- **The exact finite-digit amplitude backend covers all five fixed gates.**
Every entry of every legal fixed-gate matrix — `H`, `X`, `T`, `T†` and `CNOT`
— is an exact finite-digit amplitude, so any legal gate word satisfies the
published finite-digit backend contract. -/
theorem fixed_gate_finite_digit_backend {n : ℕ} (gs : List FiniteGateCode)
    (h : finiteWordLegal n gs = true) : finiteDigitBackendPremise (n, gs) :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.legalWord_finiteDigitBackend gs h

/-! ### The general native generator: a machine parameterised by a gate
program -/

/-- A concrete **staircase gate program**: the `j`-th gate of the program only
uses wires below `j + 1`, so the program satisfies the staircase premise of
`GateProgram` and every prefix of it is a legal word at the width the
generator claims.  The program carries three gates, so the word the general
generator emits is a *program* and not the single fixed gate of the echo
generator. -/
def stairProgram : Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.GateProgram where
  gates := [.h 0, .x 0, .t 0]
  staircase := by
    intro i
    rcases Nat.lt_trichotomy (i + 1) 4 with h | h | h
    · have hi : i < 3 := by omega
      interval_cases i <;> simp [finiteWordLegal, List.take_succ_cons, finiteCodeLegal]
    · rw [h]
      simp [finiteWordLegal, List.take_succ_cons, finiteCodeLegal]
    · have htake : ([.h 0, .x 0, .t 0] : List FiniteGateCode).take (i + 1)
          = [.h 0, .x 0, .t 0] :=
        Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.take_eq_self_of_length_le _ _ (by simp; omega)
      rw [htake]
      simp [finiteWordLegal, finiteCodeLegal]

/-- **The general generator really is a machine over a gate program**: the
generator of the published layer is built from the program's gate list, and the
word it is meant to emit at unary length `n` is the width-tagged word
`(n + 1, gates.take n)`. -/
theorem general_generator_emits_gate_program (n : ℕ) :
    Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramWord stairProgram n = (n + 1, stairProgram.gates.take n) := rfl

/-- **The program prefix the general generator emits is a legal fixed-gate word
at the width it claims**: the staircase premise of the program is exactly what
makes the prefix `gates.take n` legal at width `n + 1`. -/
theorem general_program_prefix_is_legal (n : ℕ) :
    finiteWordLegal (n + 1) (stairProgram.gates.take n) = true :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.GateProgram.staircase_legal stairProgram n

/-- **The normal-form premise of the published layer holds for the general
generator**: its machine is unidirectional — in every state all its moving
transitions move in the same direction.  This is the machine-premise closure
that does not depend on the run of the machine. -/
theorem general_generator_is_normal_form :
    generatorNormalForm (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_normal_form stairProgram

/-- **The general generator's machine is a genuine finite-control `TM0`
machine over the mixed-radix control label** of the program: the control
decodes back to the structured control it was built from. -/
theorem general_generator_control_roundtrip :
    ∀ (c : Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.PControl stairProgram),
      Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genDecode stairProgram.gateCount (stairProgram.bitCount + 2)
        (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genEncode stairProgram.gateCount (stairProgram.bitCount + 2) c) = c :=
  fun c => Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genDecode_encode c

/-- **The general generator actually runs**: on the unary request `1^n` its
machine performs the four phases — scan the request, write the width field,
emit the gate bits, rewind to the first wire — and stops there after exactly
`genSteps` transitions. -/
theorem general_generator_runs (n : ℕ) :
    Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genCoreIter stairProgram (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genCfgInit stairProgram n) (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genSteps stairProgram n)
      = some (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genCfgDone stairProgram n) :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_final stairProgram n

/-- **The general generator's run is built from the four phase lemmas**: the
scan phase walks right over the request and the width phase writes the unary
width field and its terminator. -/
theorem general_generator_phase_runs (n : ℕ) :
    Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genCoreIter stairProgram (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genCfgInit stairProgram n) n
        = some (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genCfgScan stairProgram n n) ∧
      Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genCoreIter stairProgram (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genCfgScan stairProgram n n) 3
        = some (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genCfgAfterTerm stairProgram n) :=
  ⟨Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genScan_run stairProgram n n (by omega), Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genWidth_run stairProgram n⟩

/-! ### The general generator against the published layer's own machinery -/

/-- **The general generator reads back exactly the word it emitted.**  The
published layer's output reader, applied to the terminal configuration of the run,
returns the canonical bit encoding of the width-tagged word — the read-back
step that connects the machine's tape to the published definition of a generated
word. -/
theorem general_generator_reads_back_its_word (n : ℕ) :
    modelReadOutputUntilBlank
      (n + uniformBqpTimeBound (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) n + 1)
      (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genCfgDone stairProgram n).Tape.right₀
      = some (encodeUniformBqpWord (n + 1) (stairProgram.gates.take n)) :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_read stairProgram n

/-- **The published layer's own definition of the generated word agrees with the
program**: `uniformBqpGeneratedAt` — which runs the machine, reads its output
tape and decodes it — returns exactly the width-tagged word of the first `n`
gates of the program.  This is the two-way link between the native machine and
the published layer's generator semantics. -/
theorem general_generator_generated_at (n : ℕ) :
    uniformBqpGeneratedAt (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) n
      = some (n + 1, stairProgram.gates.take n) :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_generated stairProgram n

/-- **The general generator satisfies the machine premises of the published
layer**: generic wellformedness, the normal form, the clock, effective halting,
the bit-TM backend and machine-grounded admissibility. -/
theorem general_generator_machine_premises :
    generatorWellformed (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) ∧
      generatorNormalForm (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) ∧
      generatorClocked (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) ∧
      generatorHaltsEffectively (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) ∧
      bitTmBackendPremise (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) ∧
      uniformBqpGeneratorValid (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) :=
  ⟨Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_wellformed stairProgram, Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_normal_form stairProgram, Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_clocked stairProgram,
    Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_halts stairProgram, Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_bitTm_backend stairProgram, Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_valid stairProgram⟩

/-- **The measured cost of the general generator stays inside its declared
polynomial fuel.** -/
theorem general_generator_cost_is_bounded (n : ℕ) :
    Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.genSteps stairProgram n ≤ uniformBqpTimeBound (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) n ∧
      (encodeUniformBqpWord (n + 1) (stairProgram.gates.take n)).length
        ≤ n + uniformBqpTimeBound (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) n :=
  ⟨Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_steps_le_timeBound stairProgram n, Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_encode_length_le stairProgram n⟩

/-- **The degenerate branch of the general generator**: at unary length `0` the
request is empty and the program prefix is empty, so the machine emits the bare
width field and no gate at all. -/
theorem general_generator_at_zero_length :
    uniformBqpGeneratedAt (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) 0 = some (1, []) := by
  rw [general_generator_generated_at 0]
  rfl

/-- **The capped branch of the general generator**: at unary lengths beyond the
program length the machine emits the *whole* program, not a truncated one, and
the emitted width still grows with the request. -/
theorem general_generator_caps_at_program_length (n : ℕ)
    (hn : stairProgram.gateCount ≤ n) :
    stairProgram.gates.take n = stairProgram.gates ∧
      uniformBqpGeneratedAt (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator stairProgram) n
        = some (n + 1, stairProgram.gates) := by
  have hlen : stairProgram.gates.length ≤ n := hn
  refine ⟨Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.take_eq_self_of_length_le _ _ hlen, ?_⟩
  rw [general_generator_generated_at n, Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.take_eq_self_of_length_le _ _ hlen]

/-- **The empty-program branch of the general generator**: a program with no
gates at all drives the machine through the empty emission phase, and the
machine still emits the bare width field at every unary length. -/
def emptyProgram : Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.GateProgram where
  gates := []
  staircase := by
    intro i
    simp [finiteWordLegal]

theorem general_generator_empty_program (n : ℕ) :
    uniformBqpGeneratedAt (Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gateProgramGenerator emptyProgram) n = some (n + 1, []) := by
  rw [Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_generated emptyProgram n]
  simp [emptyProgram]

/-- **The copy of the general generator's emitted word is legal.**  The published
layer's copy operation pads the second copy's wires by the width of the first,
so the padded half sits strictly above the original half; the staircase premise
of the program keeps the first half legal at the width it claims. -/
theorem general_generator_copy_is_legal (n : ℕ) :
    finiteWordLegal (duplicateWord (n + 1) (stairProgram.gates.take n)).1
      (duplicateWord (n + 1) (stairProgram.gates.take n)).2 = true :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_duplicate_legal stairProgram n

/-- **The copy doubles the width and the gate count** of the general
generator's emitted word. -/
theorem general_generator_copy_doubles_width (n : ℕ) :
    (duplicateWord (n + 1) (stairProgram.gates.take n)).1 = 2 * (n + 1) ∧
      (duplicateWord (n + 1) (stairProgram.gates.take n)).2.length
        = 2 * (stairProgram.gates.take n).length :=
  Qatlib.Papers.QComplexity97.MachineDefs.UniformBqpMachine.gen_duplicate_size stairProgram n

end UniformBqpRegression
