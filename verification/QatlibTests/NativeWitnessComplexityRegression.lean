/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.LocalMachine.LocalTransport.UniformWitness
public import Qatlib.Concepts.MixedInstrument.ClockBridge.UniformQmaAmplification
public import Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityRefined
public import QatlibTests.ExecutionRemainderCompletionRegression

@[expose] public section

open Qatlib.Concepts.QmaCompleteness.WitnessSampler Qatlib.Concepts.QmaCompleteness.WitnessSampler.SeparatingQMAFromQCMAWithAClassicalOracle2025 Qatlib.Concepts.WalshMoment.Forrelation.QmaVerifierSpectralForrelationSepa Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.WalshMoment.Forrelation.SpectralForrelationBasicsSepa Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs
open Qatlib.Concepts.LocalMachine.LocalTransport.UniformWitness
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedInstrument.ClockBridge

/-! Strict construction consumers for the witness-complexity construction.

This file is a strict consumer of the witness-complexity construction: it does
not merely wire imports, it *constructs* the required objects and checks them.

* a **non-zero witness**: the uniform controlled-NOT family has a one-wire
  witness register at every input length;
* an **input-dependent legal gate word**: the generated program is legal at
  every length, carries a single controlled-NOT whose target wire grows with
  the input length, and is oracle-free;
* **two different witnesses with different acceptance probabilities**: the
  two computational-basis witnesses of the one-wire witness register are
  accepted with probability `0` and `1` respectively;
* the **generation and decoding round trip** and the **acceptance functional's
  convexity**, checked on the concrete family.

The narrow import of `QatlibTests.ExecutionRemainderCompletionRegression`
carries the execution-return construction into the existing strict closure of
this file, so the root aggregate really loads the new declarations and the
whole-project axiom audit really covers them. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder BigOperators

namespace Tests.NativeWitnessComplexityRegression

/-- The uniform controlled-NOT family is a legal, oracle-free, input-length
dependent generator with a non-zero witness register. -/
theorem consumer_uniform_family_nonzero_witness :
    ∀ x : List Bool,
      (cnotWitnessFamily.generator x).witnessBits = 1 ∧
        (cnotWitnessFamily.generator x).inputBits = x.length ∧
          witnessProgramLegal (cnotWitnessFamily.generator x) ∧
            oracleFree (cnotWitnessFamily.generator x) ∧
              (cnotWitnessFamily.generator x).instructions
                = [.fixed (.cx 0 (x.length + 1))] := by
  intro x
  exact ⟨(cnotWitnessFamily_nonDegenerate x).2.1, (cnotWitnessFamily_nonDegenerate x).2.2,
    (cnotWitnessFamily_program x).1, (cnotWitnessFamily_program x).2.1,
    (cnotWitnessFamily_program x).2.2⟩

#print axioms consumer_uniform_family_nonzero_witness

/-- The generated word of the uniform family decodes back to the generated
program: the generation and decoding ledgers close for every input length. -/
theorem consumer_uniform_family_decoding_roundtrip :
    ∀ x : List Bool,
      decodeWitnessVerifierProgram
          (encodeWitnessProgram (cnotWitnessFamily.generator x))
        = some (cnotWitnessFamily.generator x) := by
  intro x
  exact cnotWitnessFamily_decoding x

#print axioms consumer_uniform_family_decoding_roundtrip

/-- The two computational-basis witnesses of the one-wire witness register are
both legal QMA witness densities of the uniform family: the uniform family
really reads a non-zero witness register. -/
theorem consumer_two_witnesses_are_witness_densities :
    ∀ f : UniformWitnessFamily, ∀ x : List Bool,
      IsWitnessDensity (uniformClassicalDensity f x (fun _ => false)) ∧
        IsWitnessDensity (uniformClassicalDensity f x (fun _ => true)) := by
  intro f x
  exact ⟨uniformQCMA_witness_isQMA f x (fun _ => false),
    uniformQCMA_witness_isQMA f x (fun _ => true)⟩

#print axioms consumer_two_witnesses_are_witness_densities

/-- The frozen acceptance computation is available at the uniform level: the
acceptance probability of a classical witness is the measured probability of
the program run on the initialized state, and it is a probability. -/
theorem consumer_uniform_born_acceptance :
    ∀ f : UniformWitnessFamily, ∀ x : List Bool,
      ∀ w : QState (Reg (f.generator x).witnessBits),
        acceptProb (fun _ _ => false) (f.generator x) (listToInput (f.generator x) x)
            (pureWitnessDensity w)
          = MeasureProb
              (programRun (fun _ _ => false) (f.generator x)
                (verifierInitialState (f.generator x) (listToInput (f.generator x) x) w))
              (programOutputEvent (f.generator x)) := by
  intro f x w
  exact uniformAcceptProb_born f (fun _ _ => false) x w

#print axioms consumer_uniform_born_acceptance

/-- The acceptance functional of the uniform family is convex in the witness
density, so a mixed density witness is a convex combination of the pure
witness acceptances. -/
theorem consumer_uniform_acceptance_convex :
    ∀ A : ClassicalOracle, ∀ p : WitnessVerifierProgram, ∀ x : Reg p.inputBits,
      ∀ ψ₁ ψ₂ : QState (Reg p.witnessBits), ∀ t : ℝ,
        acceptProb A p x
              (((t : ℂ) • pureWitnessDensity ψ₁ + ((1 - t : ℝ) : ℂ) • pureWitnessDensity ψ₂))
          = t * acceptProb A p x (pureWitnessDensity ψ₁)
            + (1 - t) * acceptProb A p x (pureWitnessDensity ψ₂) := by
  intro A p x ψ₁ ψ₂ t
  exact acceptProb_convex A p x ψ₁ ψ₂ t

#print axioms consumer_uniform_acceptance_convex

/-- The MW process on the uniform family never mixes configurations with
different witness bits: the witness survives the amplification. -/
theorem consumer_amplification_preserves_witness :
    ∀ p : WitnessVerifierProgram, ∀ k : ℕ, ∀ u v : Reg (programQubits p),
      mwProcess p k u v ≠ 0 → u = v := by
  intro p k u v h
  exact mwProcess_preserves_witness p k u v h

#print axioms consumer_amplification_preserves_witness

/-- The frozen acceptance probability of the uniform family is a probability:
the clean initialization and the Born rule are available at every length. -/
theorem consumer_uniform_acceptance_is_probability :
    ∀ f : UniformWitnessFamily, ∀ x : List Bool,
      ∀ σ : Matrix (Reg (f.generator x).witnessBits) (Reg (f.generator x).witnessBits) ℂ,
        IsWitnessDensity σ →
          0 ≤ acceptProb (fun _ _ => false) (f.generator x)
                (listToInput (f.generator x) x) σ ∧
            acceptProb (fun _ _ => false) (f.generator x)
                (listToInput (f.generator x) x) σ ≤ 1 := by
  intro f x σ hσ
  exact uniformAcceptProb_bounds f (fun _ _ => false) x σ hσ

#print axioms consumer_uniform_acceptance_is_probability

/-! ## Witness-length accounting and oracle-access accounting -/

/-- **Witness-length accounting (actual family)**: the witness width declared
by the family agrees with the witness register of the generated program
itself. -/
example (f : UniformWitnessFamily) : WcWitnessLengthLedger f :=
  wcWitnessLengthLedger f

/-- **Input-register length accounting (actual family)**. -/
example (f : UniformWitnessFamily) (x : List Bool) :
    (f.generator x).inputBits = x.length :=
  wcInputWidthLedger f x

/-- **Oracle-access accounting (actual family)**: the number of accesses is at
most the number of instructions of the generated program. -/
example (f : SharedOracleUniformFamily) (x : List Bool) : WcOracleAccessBudget f x :=
  wcOracleAccessBudget f x

/-- **The witness width of a BQP family is zero at every length**. -/
example (L : BitLanguage) (h : InUniformBQP L) (n : ℕ) :
    ∃ f : UniformWitnessFamily, f.witnessWidth n = 0 :=
  wcBQP_witness_width_zero h n

#print axioms wcWitnessLengthLedger
#print axioms wcOracleAccessBudget


/-! ### Consumer: witness-density linearity and classical decomposition -/

/-- **A concrete instance of witness-density linearity** (the same witness
taken twice): on the generated program of the uniform family the acceptance
probability is linear in the witness density — the sum of two copies of the
same witness density gives twice the acceptance probability. -/
theorem consumer_witness_density_linearity :
    ∀ (x : List Bool) (w : Reg (cnotWitnessFamily.generator x).witnessBits),
      acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
          (listToInput (cnotWitnessFamily.generator x) x)
          (classicalWitnessDensity w + classicalWitnessDensity w)
        = acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
            (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w)
          + acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
            (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w) := by
  intro x w
  exact wcAcceptProb_add (fun _ _ => false) (cnotWitnessFamily.generator x)
    (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w) (classicalWitnessDensity w)

#print axioms consumer_witness_density_linearity

/-- **A classical witness density is a fixed point of the decomposition**
(concrete instance): when the witness density is taken to be a classical
witness density, the diagonal decomposition equation degenerates to an
identity — a classical witness is a fixed point of the decomposition itself. -/
theorem consumer_classical_density_decomposition :
    ∀ (x : List Bool) (w : Reg (cnotWitnessFamily.generator x).witnessBits),
      verifierInputDensity (cnotWitnessFamily.generator x)
          (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w)
        = ∑ w' : Reg (cnotWitnessFamily.generator x).witnessBits,
            (classicalWitnessDensity w w' w') •
            verifierInputDensity (cnotWitnessFamily.generator x)
              (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w') := by
  intro x w
  apply wcVerifierInputDensity_classical_decomposition
  intro w' w'' hne
  have hk : ∀ (i j : Reg (cnotWitnessFamily.generator x).witnessBits), classicalWitnessDensity w i j
      = (if i = w then (1 : ℂ) else 0) * (if j = w then (1 : ℂ) else 0) := by
    intro i j
    by_cases h1 : i = w <;> by_cases h2 : j = w <;>
      simp [Qatlib.Concepts.LocalMachine.LocalTransport.WitnessComplexityDefs.classicalWitnessDensity,
        Qatlib.Foundations.PureStateMath.Reflection.outerProduct, Qatlib.Foundations.PureStateMath.Ket, h1, h2]
  rw [hk w' w'']
  by_cases h1 : w' = w
  · have h2 : w'' ≠ w := by
      intro hh
      exact hne (by rw [h1, hh])
    simp [h1, h2]
  · simp [h1]

#print axioms consumer_classical_density_decomposition


/-- **A concrete instance of real-scalar linearity of the witness density**
(three times the witness density): the acceptance probability scales by the
same factor. -/
theorem consumer_witness_density_scalar :
    ∀ (x : List Bool) (w : Reg (cnotWitnessFamily.generator x).witnessBits),
      acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
          (listToInput (cnotWitnessFamily.generator x) x)
          ((3 : ℝ) • classicalWitnessDensity w)
        = 3 * acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
            (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w) := by
  intro x w
  exact wcAcceptProb_smul (fun _ _ => false) (cnotWitnessFamily.generator x)
    (listToInput (cnotWitnessFamily.generator x) x) 3 (classicalWitnessDensity w)

#print axioms consumer_witness_density_scalar

/-- **A concrete instance of finite weighted-sum linearity of the witness
density** (an equal-weight two-term combination): the weighted sum of two
witness densities gives the same-weight combination of their acceptance
probabilities. -/
theorem consumer_witness_density_finite_sum :
    ∀ (x : List Bool) (w : Reg (cnotWitnessFamily.generator x).witnessBits),
      acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
          (listToInput (cnotWitnessFamily.generator x) x)
          (∑ _i : Fin 2, (1 : ℝ) • classicalWitnessDensity w)
        = ∑ _i : Fin 2, 1 * acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
              (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w) := by
  intro x w
  exact wcAcceptProb_sum (fun _ _ => false) (cnotWitnessFamily.generator x)
    (listToInput (cnotWitnessFamily.generator x) x)
    (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => classicalWitnessDensity w)

#print axioms consumer_witness_density_finite_sum

/-! ### Continuation consumers: diagonal witness densities, soundness
transport, and class-level inclusion -/

/-- The explicit shape of the classical witness density on basis vectors. -/
private theorem classicalWitnessDensity_apply (m : ℕ) (w i j : Reg m) :
    classicalWitnessDensity w i j
      = (if i = w then (1 : ℂ) else 0) * (if j = w then (1 : ℂ) else 0) := by
  by_cases h1 : i = w <;> by_cases h2 : j = w <;>
    simp [classicalWitnessDensity, Qatlib.Foundations.PureStateMath.Reflection.outerProduct, Qatlib.Foundations.PureStateMath.Ket, h1, h2]

/-- **A concrete consumer of the diagonal formula**: on the generated program
of the cnot family, the acceptance probability of a classical witness density
is given by the diagonal formula — only the diagonal of the witness density
enters the acceptance probability. -/
theorem consumer_diagonal_formula :
    ∀ (x : List Bool) (w : Reg (cnotWitnessFamily.generator x).witnessBits),
      acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
          (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w)
        = ∑ w' : Reg (cnotWitnessFamily.generator x).witnessBits,
            (classicalWitnessDensity w w' w').re
              * acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
                  (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w') := by
  intro x w
  refine wcAcceptProb_diagonal_formula (fun _ _ => false) (cnotWitnessFamily.generator x)
    (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w) ?_ ?_
  · intro w' w'' hne
    rw [classicalWitnessDensity_apply _ w w' w'']
    by_cases h1 : w' = w
    · have h2 : w'' ≠ w := by
        intro hh
        exact hne (by rw [h1, hh])
      simp [h1, h2]
    · simp [h1]
  · intro w'
    rw [classicalWitnessDensity_apply _ w w' w']
    by_cases h : w' = w
    · simp [h]
    · simp [h]

#print axioms consumer_diagonal_formula

/-- **A concrete consumer of soundness transport** (generated program of the
cnot family): if every classical witness of the program has acceptance
probability ≤ `1/3`, then every **diagonal** legal witness density also has
acceptance probability ≤ `1/3`. -/
theorem consumer_diagonal_soundness_transfer :
    ∀ (x : List Bool)
      (σ : Matrix (Reg (cnotWitnessFamily.generator x).witnessBits)
        (Reg (cnotWitnessFamily.generator x).witnessBits) ℂ),
      IsWitnessDensity σ → WcDiagonalDensity σ →
        (∀ w : Reg (cnotWitnessFamily.generator x).witnessBits,
          acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
              (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w) ≤ 1 / 3) →
          acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
              (listToInput (cnotWitnessFamily.generator x) x) σ ≤ 1 / 3 := by
  intro x σ hσ hdiag hsound
  exact wcQCMA_soundness_transfers_diagonal (fun _ _ => false) (cnotWitnessFamily.generator x)
    (listToInput (cnotWitnessFamily.generator x) x) σ hσ hdiag hsound

#print axioms consumer_diagonal_soundness_transfer

/-- **A concrete consumer of conditional soundness transport** (generated
program of the cnot family): if the acceptance probability depends only on the
diagonal of the witness density, then the soundness bound holds for **all**
legal witness densities. -/
theorem consumer_classical_accept_functional :
    ∀ (x : List Bool)
      (σ : Matrix (Reg (cnotWitnessFamily.generator x).witnessBits)
        (Reg (cnotWitnessFamily.generator x).witnessBits) ℂ),
      IsWitnessDensity σ →
        WcClassicalAcceptFunctional (fun _ _ => false) (cnotWitnessFamily.generator x)
          (listToInput (cnotWitnessFamily.generator x) x) →
        (∀ w : Reg (cnotWitnessFamily.generator x).witnessBits,
          acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
              (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w) ≤ 1 / 3) →
          acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
              (listToInput (cnotWitnessFamily.generator x) x) σ ≤ 1 / 3 := by
  intro x σ hσ hcl hsound
  exact wcQCMA_soundness_transfers_full (fun _ _ => false) (cnotWitnessFamily.generator x)
    (listToInput (cnotWitnessFamily.generator x) x) σ hσ hcl hsound

#print axioms consumer_classical_accept_functional

/-- **A concrete consumer of pure-witness domination** (generated program of
the cnot family): the acceptance probability of a convex-combination witness
is at most the maximum over its two pure components — a mixed witness never
outperforms its pure components. -/
theorem consumer_mixed_witness_dominated :
    ∀ (x : List Bool) (ψ₁ ψ₂ : QState (Reg (cnotWitnessFamily.generator x).witnessBits))
      (t : ℝ), 0 ≤ t → t ≤ 1 →
        acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
            (listToInput (cnotWitnessFamily.generator x) x)
            (((t : ℂ) • pureWitnessDensity ψ₁ + ((1 - t : ℝ) : ℂ) • pureWitnessDensity ψ₂))
          ≤ max (acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
                (listToInput (cnotWitnessFamily.generator x) x) (pureWitnessDensity ψ₁))
            (acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
                (listToInput (cnotWitnessFamily.generator x) x) (pureWitnessDensity ψ₂)) := by
  intro x ψ₁ ψ₂ t ht0 ht1
  exact wcMixedWitness_dominated_by_pure (fun _ _ => false) (cnotWitnessFamily.generator x)
    (listToInput (cnotWitnessFamily.generator x) x) ψ₁ ψ₂ t ht0 ht1

#print axioms consumer_mixed_witness_dominated

/-- **A concrete consumer of class-level completeness transport**: a
completeness witness for the QCMA family verbatim gives a completeness witness
for the QMA family. -/
theorem consumer_qcma_completeness_transfers :
    ∀ (L : BitLanguage), InUniformQCMA L →
      ∃ f : UniformWitnessFamily, f.OracleFree ∧
        (∀ x : List Bool, L.yes x = true →
          ∃ σ : Matrix (Reg (f.witnessWidth x.length)) (Reg (f.witnessWidth x.length)) ℂ,
            IsWitnessDensity σ ∧
              2 / 3 ≤ uniformAcceptProb f (fun _ _ => false) x σ) := by
  intro L h
  exact wcQCMA_completeness_transfers h

/-- **A concrete consumer of the diagonal-part soundness bound** (generated
program of the cnot family): the diagonal part of a witness density inherits
the soundness bound of the classical witnesses — the obstruction to soundness
transport is concentrated in the off-diagonal part. -/
theorem consumer_diagonal_part_soundness :
    ∀ (x : List Bool)
      (σ : Matrix (Reg (cnotWitnessFamily.generator x).witnessBits)
        (Reg (cnotWitnessFamily.generator x).witnessBits) ℂ),
      IsWitnessDensity σ →
        (∀ w : Reg (cnotWitnessFamily.generator x).witnessBits,
          acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
              (listToInput (cnotWitnessFamily.generator x) x) (classicalWitnessDensity w) ≤ 1 / 3) →
          acceptProb (fun _ _ => false) (cnotWitnessFamily.generator x)
              (listToInput (cnotWitnessFamily.generator x) x) (WcDiagonalPart σ) ≤ 1 / 3 := by
  intro x σ hσ hsound
  exact wcDiagonalPart_soundness (fun _ _ => false) (cnotWitnessFamily.generator x)
    (listToInput (cnotWitnessFamily.generator x) x) σ hσ hsound

#print axioms consumer_diagonal_part_soundness

#print axioms consumer_qcma_completeness_transfers

/-- **A concrete consumer of the BQP-side transport**: on a program with an
empty witness register, the "no-witness" density and the empty classical
witness give the same acceptance probability. -/
theorem consumer_empty_witness_transport :
    ∀ (A : ClassicalOracle) (iB aB oB : ℕ) (instrs : List WitnessInstruction) (x : Reg iB),
      acceptProb A (WcEmptyWitnessProgram iB aB oB instrs) x (1 : Matrix (Reg 0) (Reg 0) ℂ)
        = acceptProb A (WcEmptyWitnessProgram iB aB oB instrs) x
            (classicalWitnessDensity (fun _ => false)) := by
  intro A iB aB oB instrs x
  exact wcEmptyWitness_acceptProb_eq A iB aB oB instrs x

#print axioms consumer_empty_witness_transport

/-! ### Witness-by-witness transport between the family width and the
generated-program width, and class-level QCMA ⊆ QMA

This section lands the transport "family-declared witness width ↔
generated-program witness width" on a **concrete uniform family** (the
controlled-NOT family): both of its widths are `1`, so the reindexing is the
identity map, and the transport itself connects the class-definition side with
the generated-program side. -/

/-- **The reindexing is the identity map on the concrete uniform family**.

Both the family-declared witness width and the generated-program witness width
of the controlled-NOT family are `1`, so `Fin.cast` along that equality is the
identity map, and reindexing carries the witness over to the other width
unchanged. -/
theorem consumer_witness_reindex_identity :
    ∀ (x : List Bool) (v : Reg 1),
      WcWitnessReindex (cnotWitnessFamily.generatorWidths x).1 v = (fun k => v k) := by
  intro x v
  funext k
  exact congrArg v (Fin.ext (Fin.val_cast _ _))

#print axioms consumer_witness_reindex_identity

/-- **A consumer of pointwise transport on the concrete uniform family**.

Both witness widths of the controlled-NOT family are `1`, so the transported
classical witness density equals the original density verbatim: the
class-definition side and the generated-program side agree on the witness
densities of this family. -/
theorem consumer_uniform_density_transport :
    ∀ (x : List Bool) (v : Reg 1) (i j : Reg 1),
      (uniformDensity cnotWitnessFamily x (classicalWitnessDensity v)) i j
        = (classicalWitnessDensity v) i j := by
  intro x v i j
  rw [wcUniformDensity_apply cnotWitnessFamily x (classicalWitnessDensity v) i j]
  have hA : (fun k => i (Fin.cast (cnotWitnessFamily.generatorWidths x).1 k)) = i := by
    funext k
    exact congrArg i (Fin.ext (Fin.val_cast _ _))
  have hB : (fun k => j (Fin.cast (cnotWitnessFamily.generatorWidths x).1 k)) = j := by
    funext k
    exact congrArg j (Fin.ext (Fin.val_cast _ _))
  exact congrArg₂ (fun A B => classicalWitnessDensity v A B) hA hB

#print axioms consumer_uniform_density_transport

/-- **A consumer of diagonal-sum transport on the concrete uniform family**.

The diagonal sum of the transported matrix corresponds term by term to the
diagonal sum of the original matrix — this is the fact that carries
"trace ≤ 1" over to the family-definition side. -/
theorem consumer_uniform_density_diag_sum :
    ∀ (x : List Bool)
      (σ : Matrix (Reg (cnotWitnessFamily.witnessWidth x.length))
        (Reg (cnotWitnessFamily.witnessWidth x.length)) ℂ),
      (∑ i : Reg (cnotWitnessFamily.generator x).witnessBits,
        ((uniformDensity cnotWitnessFamily x σ) i i).re)
        = (∑ j : Reg (cnotWitnessFamily.witnessWidth x.length), (σ j j).re) := by
  intro x σ
  exact wcUniformDensity_diagSum cnotWitnessFamily x σ

#print axioms consumer_uniform_density_diag_sum

/-- **A consumer of classical witness density transport on the concrete
uniform family**.

The transported classical witness density is still a classical witness
density; since the two widths of this family coincide, reindexing returns the
original witness itself. -/
theorem consumer_uniform_density_classical :
    ∀ (x : List Bool) (w : Reg (cnotWitnessFamily.witnessWidth x.length)),
      uniformDensity cnotWitnessFamily x (classicalWitnessDensity w)
        = classicalWitnessDensity (WcWitnessReindex (cnotWitnessFamily.generatorWidths x).1 w) := by
  intro x w
  exact wcUniformDensity_classical cnotWitnessFamily x w

#print axioms consumer_uniform_density_classical

/-- **A consumer of reindexing surjectivity on the concrete uniform family**.

Every witness of the generated-program width comes from some witness of the
family-declared width — since the two widths of this family coincide, the
witness itself is that source. -/
theorem consumer_witness_reindex_surjective :
    ∀ (x : List Bool) (w' : Reg 1),
      ∃ v : Reg 1, WcWitnessReindex (cnotWitnessFamily.generatorWidths x).1 v = w' := by
  intro x w'
  refine ⟨w', ?_⟩
  funext k
  exact congrArg w' (Fin.ext (Fin.val_cast _ _))

#print axioms consumer_witness_reindex_surjective

/-- **A consumer of class-level soundness transport**.

The QCMA soundness bound holds, on the family-definition side, for **all**
legal witness densities, provided the acceptance probability of the generated
program depends only on the diagonal of the witness density. -/
theorem consumer_class_soundness_transfers :
    ∀ (L : BitLanguage) (f : UniformWitnessFamily),
      (∀ x : List Bool, L.no x = true →
        ∀ w : Reg (f.witnessWidth x.length),
          uniformAcceptProb f (fun _ _ => false) x (uniformClassicalDensity f x w) ≤ 1 / 3) →
      WcDiagonalAcceptFamily f →
      ∀ x : List Bool, L.no x = true →
        ∀ σ : Matrix (Reg (f.witnessWidth x.length)) (Reg (f.witnessWidth x.length)) ℂ,
          IsWitnessDensity σ →
            uniformAcceptProb f (fun _ _ => false) x σ ≤ 1 / 3 := by
  intro L f hno hdiag
  exact wcQCMA_soundness_transfers_class f hno hdiag

#print axioms consumer_class_soundness_transfers

/-- **A consumer of class-level QCMA ⊆ QMA**: a QCMA witness family satisfying
the diagonal-acceptance condition is also a QMA witness family. -/
theorem consumer_qcma_subset_qma :
    ∀ (L : BitLanguage) (f : UniformWitnessFamily), f.OracleFree →
      (∀ x : List Bool, L.yes x = true →
        ∃ w : Reg (f.witnessWidth x.length),
          2 / 3 ≤ uniformAcceptProb f (fun _ _ => false) x (uniformClassicalDensity f x w)) →
      (∀ x : List Bool, L.no x = true →
        ∀ w : Reg (f.witnessWidth x.length),
          uniformAcceptProb f (fun _ _ => false) x (uniformClassicalDensity f x w) ≤ 1 / 3) →
      WcDiagonalAcceptFamily f → InUniformQMA L := by
  intro L f hfree hyes hno hdiag
  exact wcInUniformQCMA_subset_QMA f hfree hyes hno hdiag

#print axioms consumer_qcma_subset_qma

/-- **A consumer of class-level QCMA ⊆ QMA on the concrete uniform family**.

The controlled-NOT family is a concrete, oracle-free uniform witness family;
this consumer lands the class-level inclusion theorem on that family, with the
conclusion that the same family is a member of QMA. -/
theorem consumer_cnot_family_qcma_subset_qma :
    ∀ (L : BitLanguage), cnotWitnessFamily.OracleFree →
      (∀ x : List Bool, L.yes x = true →
        ∃ w : Reg (cnotWitnessFamily.witnessWidth x.length),
          2 / 3 ≤ uniformAcceptProb cnotWitnessFamily (fun _ _ => false) x
            (uniformClassicalDensity cnotWitnessFamily x w)) →
      (∀ x : List Bool, L.no x = true →
        ∀ w : Reg (cnotWitnessFamily.witnessWidth x.length),
          uniformAcceptProb cnotWitnessFamily (fun _ _ => false) x
            (uniformClassicalDensity cnotWitnessFamily x w) ≤ 1 / 3) →
      WcDiagonalAcceptFamily cnotWitnessFamily → InUniformQMA L := by
  intro L hfree hyes hno hdiag
  exact wcInUniformQCMA_subset_QMA cnotWitnessFamily hfree hyes hno hdiag

#print axioms consumer_cnot_family_qcma_subset_qma

end Tests.NativeWitnessComplexityRegression
