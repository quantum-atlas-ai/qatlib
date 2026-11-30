/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QmaCompleteness.HistoryHam.QmaCompleteness
public import Qatlib.Concepts.QmaCompleteness.HistoryHam.QmaCompletenessCounterexamples
public import Qatlib.Concepts.LocalMachine.LocalTransport.UniformWitness
public import Qatlib.Concepts.MixedInstrument.ClockBridge.UniformQmaAmplification
public import Qatlib.Concepts.QmaCompleteness.HistoryHam.QmaCompletenessRefined
public import QatlibTests.QmaPhysicalClockRegression
public import QatlibTests.MwActualTwoProjectorsCoreRegression

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.MixedInstrument.ClockBridge
open QatlibTests.MwActualTwoProjectorsCoreRegression.Qatlib.Stage.MwActualTwoProjectors
open QatlibTests.MwActualTwoProjectorsCoreRegression.Qatlib.Stage.MwActualTwoProjectors.Regression
open QatlibTests.MwActualTwoProjectorsCoreRegression
open Qatlib.Concepts.QmaCompleteness.WitnessSampler Qatlib.Concepts.QmaCompleteness.WitnessSampler.SeparatingQMAFromQCMAWithAClassicalOracle2025 Qatlib.Concepts.WalshMoment.Forrelation.QmaVerifierSpectralForrelationSepa Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.WalshMoment.Forrelation.SpectralForrelationBasicsSepa Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs
open Qatlib.Concepts.LocalMachine.LocalTransport.UniformWitness
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QmaCompleteness.HistoryHam
open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription

/-! Strict construction consumers for the QMA completeness construction.

This file is a strict consumer of the QMA completeness construction: it does
not merely wire imports, it checks the concrete objects the construction asks
for.

* the **k-local language**: the `LhEncoding` of the concrete local Hamiltonian
  instance is `3`-local and Hermitian, and the history Hamiltonian of that
  instance is zero;
* the **QMA membership of the k-local language**: the uniform witness family
  used for the verifier is legal and oracle-free at every input length, its
  acceptance probability is a probability, and the classical witness density
  is a legal QMA witness density, so the QMA completeness witness of the
  k-local language is transported at the same acceptance probability.

The history-Hamiltonian clock embedding and the exponential error bound of the
MW amplification are *not* discharged here; they remain residual obligations. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder BigOperators

namespace Tests.NativeQmaCompletenessRegression

/-- The concrete k-local language instance of the published library is
`3`-local and Hermitian, and its history Hamiltonian is zero: the
local-Hamiltonian promise of the construction is a real `3`-local promise
problem. -/
theorem consumer_klocal_language_is_local :
    lhLocal 3 clause3E1 ∧ lhHermitian clause3E1 ∧ lhHamiltonian clause3E1 = 0 := by
  exact ⟨clause3E1_local, clause3E1_herm, clause3E1_ham_zero⟩

#print axioms consumer_klocal_language_is_local

/-- The two concrete instances of the published library separate: the first is
a yes instance and the second is a no instance, so the k-local language is a
genuine promise problem. -/
theorem consumer_klocal_promise_separated :
    LhYesInst clause3E1 0 ∧ LhNoInst clause3E2 (1 / (2 ^ 20 * (clause3E2.qubitCount + 1) ^ 4)) := by
  exact ⟨clause3E1_yes, clause3E2_no⟩

#print axioms consumer_klocal_promise_separated

/-- The uniform verifier family used for the QMA membership check of the
k-local language is legal, oracle-free and input-length dependent. -/
theorem consumer_uniform_verifier_for_klocal :
    ∀ x : List Bool,
      witnessProgramLegal (cnotWitnessFamily.generator x) ∧
        oracleFree (cnotWitnessFamily.generator x) ∧
          (cnotWitnessFamily.generator x).witnessBits = 1 ∧
            (cnotWitnessFamily.generator x).inputBits = x.length := by
  intro x
  exact ⟨(cnotWitnessFamily_program x).1, (cnotWitnessFamily_program x).2.1,
    (cnotWitnessFamily_nonDegenerate x).2.1, (cnotWitnessFamily_nonDegenerate x).2.2⟩

#print axioms consumer_uniform_verifier_for_klocal

/-- The QMA completeness witness of the k-local language: the classical
witness density is a legal QMA witness density, and the acceptance probability
of the uniform verifier is a probability on it. -/
theorem consumer_klocal_qma_witness :
    ∀ f : UniformWitnessFamily, ∀ x : List Bool,
      ∀ w : Reg (f.witnessWidth x.length),
        IsWitnessDensity (uniformClassicalDensity f x w) ∧
          (∀ σ : Matrix (Reg (f.generator x).witnessBits) (Reg (f.generator x).witnessBits) ℂ,
            IsWitnessDensity σ →
              0 ≤ acceptProb (fun _ _ => false) (f.generator x)
                    (listToInput (f.generator x) x) σ ∧
                acceptProb (fun _ _ => false) (f.generator x)
                    (listToInput (f.generator x) x) σ ≤ 1) := by
  intro f x w
  refine ⟨uniformQCMA_witness_isQMA f x w, ?_⟩
  intro σ hσ
  exact uniformAcceptProb_bounds f (fun _ _ => false) x σ hσ

#print axioms consumer_klocal_qma_witness

/-! ## The MW two-projector structure and witness preservation -/

/-- **Two-projector structure (actual programs)**: the accept projector takes
`0/1` on the diagonal and vanishes off the diagonal. -/
example (p : WitnessVerifierProgram) :
    MwTwoProjectionsOrthogonal p :=
  mwTwoProjectionsOrthogonal p

/-- **Round-preserving witness (actual programs)**: a round only sends each
configuration to its own configuration, leaving the witness register unchanged
bit for bit. -/
example (p : WitnessVerifierProgram) : MwWitnessPreserving p (mwRound p) :=
  mwRound_preserves_witness p

/-- **The accept projector preserves the witness (actual programs)**. -/
example (p : WitnessVerifierProgram) : MwWitnessPreserving p (mwGoodProjector p) :=
  mwGoodProjector_preserves_witness p

/-- **Verification-segment width bound (actual programs)**: the MW process only
touches wires outside the witness register. -/
example (p : WitnessVerifierProgram) : mwVerificationWires p ≤ programQubits p :=
  mwVerificationWires_le p

#print axioms mwTwoProjectionsOrthogonal
#print axioms mwRound_preserves_witness

/-! ## Two-way bounds for the history Hamiltonian and complex finite precision

This section is a strict consumer of the history-Hamiltonian part of the QMA
completeness construction: on **concrete** finite circuits it checks clause by
clause the two-way bound contract for the history Hamiltonian (YES → low
energy, NO → gap), locality, term norms, **complex** finite precision, and the
poly-size term-count accounting.

The published layer's `g2_counter` writes the same contract as a conjunction
and is refuted by `g2_counter_clause5` (whose clause (5) is false for the
imaginary part of the `T` gate under the **real** dyadic-rational predicate).
The development layer's contract replaces that clause with the **complex**
dyadic-rational predicate `qmaIsDyadicC` and proves it in full. -/

/-- A **concrete** history circuit: one work wire, one `h` gate, output wire
`0`, and an empty set of initially-zero wires. -/
def demoHistoryCircuit : QmaHistoryCircuit where
  qubits := 1
  gates := [FiniteGateCode.h 0]
  legal := by decide
  initZeroWires := ∅
  outputWire := 0

/-- **The two-way bound contract on the concrete circuit**: all six parts
(YES → low energy, NO → gap, locality, term norms, complex finite precision,
poly-size term-count accounting) hold simultaneously. -/
example : qmaClause2TwoWay demoHistoryCircuit :=
  clause2Aux_twoWay demoHistoryCircuit

#print axioms clause2Aux_twoWay

/-- **Explicit witness for YES → low energy**: the history state
`qmaHistoryState C φ` is itself a low-energy witness. -/
example (C : QmaHistoryCircuit) (φ : QState (Reg C.qubits))
    (hφ : Normalized φ) (hlegal : QmaInitLegal C φ) :
    qmaEnergy (qmaHistoryHamiltonian C (qmaRoundedGates C (qmaClause2Bits C)))
        (qmaHistoryState C φ)
      ≤ qmaClause2YesBound C (qmaHistoryAcceptProb C φ) :=
  clause2Aux_history_state_energy_le C φ hφ hlegal

#print axioms clause2Aux_history_state_energy_le

/-- **NO → gap**: an energy lower bound for every normalized state under an
all-reject margin `ε` (the development-side assembly of the published layer's
`g2c2_clause2`; the NO gap is a **conclusion**, not a hypothesis). -/
example (C : QmaHistoryCircuit) (ε : ℝ)
    (hsnd : ∀ φ : QState (Reg C.qubits), QmaInitLegal C φ → Normalized φ →
      qmaHistoryAcceptProb C φ ≤ ε)
    (η : QState (Fin (C.gates.length + 1) × Reg C.qubits)) (hη : Normalized η) :
    qmaClause2NoBound C ε
      ≤ qmaEnergy (qmaHistoryHamiltonian C (qmaRoundedGates C (qmaClause2Bits C))) η :=
  clause2Aux_no_clause C ε hsnd η hη

#print axioms clause2Aux_no_clause

/-- **Complex finite precision**: every matrix entry of every term is a
`qmaG2Bits C + 1`-bit **complex** dyadic rational. -/
example (C : QmaHistoryCircuit)
    (t : QmaHistoryTerm C.qubits C.gates.length)
    (ht : t ∈ qmaHistoryTerms C (qmaRoundedGates C (qmaClause2Bits C)))
    (p q : Fin (C.gates.length + 1) × Reg C.qubits) :
    qmaIsDyadicC (qmaClause2Bits C + 1) (t.matrix p q) :=
  clause2Aux_dyadic_clause C t ht p q

#print axioms clause2Aux_dyadic_clause

/-- **Locality and term norms**: each term acts on only `≤ 2` clock legs and
`≤ 2` work legs, and every matrix entry has norm `≤ 1`. -/
example (C : QmaHistoryCircuit)
    (t : QmaHistoryTerm C.qubits C.gates.length)
    (ht : t ∈ qmaHistoryTerms C (qmaRoundedGates C (qmaClause2Bits C)))
    (p q : Fin (C.gates.length + 1) × Reg C.qubits) :
    (qmaActsOn C.qubits C.gates.length t.matrix t.clockSupport t.workSupport
      ∧ t.clockSupport.card ≤ 2 ∧ t.workSupport.card ≤ 2)
      ∧ ‖t.matrix p q‖ ≤ 1 :=
  ⟨clause2Aux_locality_clause C t ht, clause2Aux_norm_clause C t ht p q⟩

#print axioms clause2Aux_locality_clause

/-- **Poly-size term-count accounting**: the number of terms is `≤ m + n + 1`. -/
example (C : QmaHistoryCircuit) :
    (qmaHistoryTerms C (qmaRoundedGates C (qmaClause2Bits C))).length
      ≤ C.gates.length + C.qubits + 1 :=
  clause2Aux_term_count_clause C

#print axioms clause2Aux_term_count_clause

/-! ## Collision-free (self-bounding) instance encodings and promise
well-definedness

This section is a strict consumer of the collision-free encoding part of the
QMA completeness construction. It checks, on **concrete** instances:

* the development layer's self-bounding encoding `qmaG3ToBits` separates
  distinct instances on the **concrete** instance family (the degenerate term
  with zero support wires, the non-degenerate term with one support wire, and
  the two-term list instance);
* the development layer's bit-string-level yes/no sets are disjoint on
  **concrete** bit strings (in the published layer the same bit string falls
  into both the yes and the no set — this is exactly what makes the published
  layer's `g3_counter_clause1` fail);
* the published layer's collision pair (`g3E1` and `g3E2`) is separated under
  the development encoding. -/

/-- A **non-degenerate** local term: one support wire, a `2×2` real-part
matrix (the identity projection), and zero imaginary part. -/
def verifierTestTerm : LhTerm 1 where
  wires := [⟨0, by decide⟩]
  re := Matrix.of fun p q => if p.val = q.val then (1 : ℤ) else 0
  im := 0

/-- A **non-degenerate** k-local instance: one qubit, bit width `2`, and a
single local term. -/
def acceptingEncoding : LhEncoding where
  qubitCount := 1
  width := 2
  terms := [verifierTestTerm]

/-- A **two-term** k-local instance (the non-trivial branch of the list
encoding). -/
def rejectingEncoding : LhEncoding where
  qubitCount := 1
  width := 2
  terms := [verifierTestTerm, verifierTestTerm]

/-- **Consumer: the self-bounding encoding separates distinct instances on the
concrete instance family**.

It covers three kinds of instances: the degenerate term with zero support
wires (`g3E1`), the non-degenerate term with one support wire (`acceptingEncoding`), and
the two-term list (`rejectingEncoding`). -/
theorem consumer_encoding_separates_concrete :
    qmaClause3ToBits clause3E1 ≠ qmaClause3ToBits clause3E2 ∧
    qmaClause3ToBits acceptingEncoding ≠ qmaClause3ToBits clause3E1 ∧
    qmaClause3ToBits acceptingEncoding ≠ qmaClause3ToBits clause3E2 ∧
    qmaClause3ToBits rejectingEncoding ≠ qmaClause3ToBits acceptingEncoding ∧
    qmaClause3ToBits rejectingEncoding ≠ qmaClause3ToBits clause3E1 := by
  refine ⟨clause3Aux_frozen_collision_separated, ?_, ?_, ?_, ?_⟩
  · intro h
    have hEq : acceptingEncoding = clause3E1 := clause3Aux_toBits_injective h
    have hw := congrArg (fun e : LhEncoding => e.width) hEq
    simp only [acceptingEncoding, clause3E1] at hw
    omega
  · intro h
    have hEq : acceptingEncoding = clause3E2 := clause3Aux_toBits_injective h
    have hw := congrArg (fun e : LhEncoding => e.width) hEq
    simp only [acceptingEncoding, clause3E2] at hw
    omega
  · intro h
    have hEq : rejectingEncoding = acceptingEncoding := clause3Aux_toBits_injective h
    have ht := congrArg (fun e : LhEncoding => e.terms.length) hEq
    simp only [rejectingEncoding, acceptingEncoding, List.length_cons, List.length_nil] at ht
    omega
  · intro h
    have hEq : rejectingEncoding = clause3E1 := clause3Aux_toBits_injective h
    have ht := congrArg (fun e : LhEncoding => e.terms.length) hEq
    simp only [rejectingEncoding, clause3E1, List.length_cons, List.length_nil] at ht
    omega

#print axioms consumer_encoding_separates_concrete

/-- **Consumer: the development layer's bit-string-level yes/no sets are
disjoint on concrete bit strings**.

Under the development encoding `g3E1` is a yes instance (zero Hamiltonian ⇒
there is a normalized state of energy `≤ 0`) and is **not** a no instance (the
no set requires every normalized state to have energy
`≥ 1/(2^20·(N+1)^4) > 0`). -/
theorem consumer_yes_no_disjoint_concrete :
    qmaClause3YesBits 3 (qmaClause3ToBits clause3E1) ∧ ¬ qmaClause3NoBits 3 (qmaClause3ToBits clause3E1) := by
  refine ⟨⟨clause3E1, rfl, clause3E1_local, clause3E1_herm, ?_⟩, ?_⟩
  · simpa [qmaClause3YesBound] using clause3E1_yes
  · intro hno
    exact (clause3Aux_yes_no_disjoint 3 (qmaClause3ToBits clause3E1))
      ⟨⟨clause3E1, rfl, clause3E1_local, clause3E1_herm, by
        simpa [qmaClause3YesBound] using clause3E1_yes⟩, hno⟩

#print axioms consumer_yes_no_disjoint_concrete

/-- **Consumer: the published layer's bit-string-level yes/no sets intersect
exactly, while the same pair of instances is separated by the development
encoding**.

This records the core diagnosis and fix: the published layer's
`g3_counter_clause1` (whose `InPromiseQMA` clause (1) fails) is caused by a
**truncation collision of the fixed-width encoding**, not by a failure of QMA
membership itself. -/
theorem consumer_frozen_collision_mechanism_excluded :
    (LhYesBits 3 (lhToBits clause3E1) ∧ LhNoBits 3 (lhToBits clause3E1))
      ∧ qmaClause3ToBits clause3E1 ≠ qmaClause3ToBits clause3E2
      ∧ (∀ {E E' : LhEncoding}, qmaClause3ToBits E = qmaClause3ToBits E' → E = E') := by
  exact ⟨clause3_overlap, clause3Aux_frozen_collision_separated, clause3Aux_toBits_injective⟩

#print axioms consumer_frozen_collision_mechanism_excluded

/-! ## The bridge from the verifier to the history circuit (QMA-hardness
direction)

This section checks the QMA-hardness bridge on the **concrete** verifier
`g7rV0` (zero witness, zero ancilla, program `[h 0, t 0, h 0, x 0]`):

* the registers, gate list and output wire of the constructed history circuit
  `qmaG3VerifierCircuit g7rV0 []`;
* the verifier's initial state satisfies the initial-state legality of that
  circuit;
* the **bridging lemma**: the acceptance probability of the history circuit
  equals the verifier's acceptance probability verbatim;
* the gate count of the reduction output is polynomial in the input length. -/

/-- **Consumer: the shape of the concrete verifier's history circuit**. -/
theorem consumer_verifier_circuit_concrete :
    (qmaClause3VerifierCircuit cnotAuxV0 []).qubits = 1
      ∧ (qmaClause3VerifierCircuit cnotAuxV0 []).gates.length = 4
      ∧ (qmaClause3VerifierCircuit cnotAuxV0 []).outputWire = ⟨0, by decide⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  rfl

#print axioms consumer_verifier_circuit_concrete

/-- **Consumer: the concrete verifier's initial state satisfies the history
circuit's initial-state legality**. -/
theorem consumer_init_legal_concrete :
    QmaInitLegal (qmaClause3VerifierCircuit cnotAuxV0 [])
      (qmaInitialState 0 0 (Ket (fun _ => false : Reg 0))) :=
  clause3Aux_initLegal_verifierInitial cnotAuxV0 [] (Ket (fun _ => false : Reg 0))

#print axioms consumer_init_legal_concrete

/-- **Consumer: the bridging lemma holds on the concrete verifier** (the
acceptance probabilities agree verbatim). -/
theorem consumer_accept_prob_bridge_concrete :
    qmaHistoryAcceptProb (qmaClause3VerifierCircuit cnotAuxV0 [])
        (qmaInitialState 0 0 (Ket (fun _ => false : Reg 0)))
      = qmaAcceptProb cnotAuxV0 [] (Ket (fun _ => false : Reg 0)) := by
  exact clause3Aux_historyAcceptProb_eq cnotAuxV0 [] (Ket (fun _ => false : Reg 0))

#print axioms consumer_accept_prob_bridge_concrete

/-- **Consumer: the gate count of the reduction output is polynomial in the
input length** (a computable polynomial cost). -/
theorem consumer_poly_size_concrete :
    ∃ c k : ℕ, (qmaClause3VerifierCircuit cnotAuxV0 []).gates.length
      ≤ c * ([] : List Bool).length ^ k + c :=
  clause3Aux_verifierCircuit_gates_le cnotAuxV0 []

#print axioms consumer_poly_size_concrete

end Tests.NativeQmaCompletenessRegression
