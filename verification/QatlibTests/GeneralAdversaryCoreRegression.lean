/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.GeneralAdversaryEffective

@[expose] public section


namespace QatlibTests.GeneralAdversaryCoreRegression

open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.HasPrepare
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.Execution.CircuitCompile
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.GramQueryCore.GammaDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryComplexity.DegreeMethod.HasDiscard
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate
/-!
# Strict consumer for the general-adversary effective construction

Strict consumer of the construction
(`QAtlaslib.Papers.NegativeWeightsMakeAdversariesStronger2006`).

The consumer exercises the *actual* constructions on concrete
data:

* a two-input, two-coordinate, two-symbol **general (non-Boolean) alphabet**
  instance whose first coordinate separates the two inputs, with the Boolean
  output `x ↦ (x == 1)`;
* the **effective two-point cut witness** of that instance, its Hermiticity and
  its same-output vanishing, and the certified source value it realizes;
* the **certified query cost** of the cut-witness family and the **effective
  certificate search** that returns a concrete cross-output pair, on the same
  instance;
* the **general-alphabet filtered γ₂ bridge** for the same instance;
* the **degenerate domain** of the general-alphabet source values on a
  constant-coordinate instance, where the source value is the printed `⊤`
  ("unconstrained coordinate") limit and *not* the Real `x / 0 = 0` reading;
* a concrete **adaptive program** on the phase-oracle register together with a
  concrete **loss-tagged decoding**, checking that the loss branch keeps the
  whole conserved weight (no mass is deleted by post-selection) and that the
  finite **query truncation** of the program is a lossy operation whose dropped
  weight is retained;
* a concrete **general Kraus / CP-TP instrument program** (a computational-basis
  instrument node) and one that pays a query, checking the **mass conservation**
  of the native instrument execution, the **loss-tagged no-deletion law** on it,
  the **charged queries of its lost runs**, and the **lossy truncation** of an
  instrument program.

The consumer is deliberately *not* a restatement of the published contracts: it
imports only the construction under test, uses its own namespace, and does not
import the anchor `QueryComparisonCompletionRegression`.
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

-/
set_option autoImplicit false

noncomputable section

namespace GeneralAdversaryFixtures

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder ENNReal
open Qatlib.Foundations.PureStateMath
/-! ## A concrete general-alphabet instance -/

/-- The query instance: two inputs, two query coordinates, a two-symbol
alphabet; the answer to coordinate `i` is the symbol `i` itself. -/
def inst : Fin 2 → Fin 2 → Fin 2 := fun x i => if x = 0 then i else 1 - i

/-- The output computed by the instance. -/
def out : Fin 2 → Bool := fun x => x == 1

/-- The first coordinate separates the two inputs. -/
theorem inst_separates : ∃ j, inst 0 j ≠ inst 1 j := ⟨0, by decide⟩

/-- The two inputs have different outputs. -/
theorem out_ne : out 0 ≠ out 1 := by decide

/-! ## The effective two-point cut witness -/

/-- **The effective witness generation, on the concrete
instance.**  The explicit two-point cut matrix is a Hermitian witness that
vanishes on same-output pairs, and the source's general-alphabet adversary
value of the instance is at least one. -/
theorem effective_witness : ENNReal.ofReal 1 ≤ advPmValue inst out := by
  refine clause18_effective_cut_witness_endpoint inst out 0 1 out_ne inst_separates

/-- The cut witness of the concrete instance is an explicit Hermitian witness
that vanishes on same-output pairs. -/
theorem witness_shape :
    (cutWitness 0 1).IsHermitian ∧ (∀ x y, out x = out y → cutWitness 0 1 x y = 0) := by
  refine ⟨cutWitness_hermitian 0 1, ?_⟩
  intro x y h
  exact cutWitness_support (g := out) 0 1 (by decide) x y h

/-- The single nonzero entry of the cut witness already forces its operator norm
to be at least one: the norm certificate needs no optimizer. -/
theorem norm_certificate : 1 ≤ ‖cutWitness (X := (Fin 2)) 0 1‖ :=
  cutWitness_norm_ge_one (X := (Fin 2)) 0 1 (by decide)

/-- The query filters of the cut witness are either the witness itself or the
zero matrix; this is the filter certificate. -/
theorem filter_certificate :
    (∀ j, genAdvFilter inst (cutWitness (X := (Fin 2)) 0 1) j = 0 ∨
        genAdvFilter inst (cutWitness (X := (Fin 2)) 0 1) j
          = cutWitness (X := (Fin 2)) 0 1) := by
  intro j
  by_cases h : inst 0 j = inst 1 j
  · exact Or.inl (genAdvFilter_cutWitness_zero inst 0 1 j h)
  · exact Or.inr (genAdvFilter_cutWitness inst 0 1 j h)

/-! ## The general-alphabet filtered γ₂ bridge and its degenerate domain -/

/-- **The general-alphabet filtered γ₂ bridge**, on the concrete instance. -/
theorem bridge :
    genAdversaryValue inst out ≤
      filteredGamma2 (gramFunctionEvaluationMatrix out) (genFilterDelta inst) :=
  genAdversaryValue_le_queryDelta inst out

/-- Every filter-feasible witness of the concrete instance is bounded by the
general-alphabet filtered γ₂ value of that instance. -/
theorem witness_bound (Γ : Matrix (Fin 2) (Fin 2) ℂ)
    (hz : ∀ x y, out x = out y → Γ x y = 0)
    (hfilter : ∀ j, ‖genFilterDelta inst j ⊙ Γ‖ ≤ 1) :
    ENNReal.ofReal ‖Γ‖ ≤ filteredGamma2 (gramFunctionEvaluationMatrix out) (genFilterDelta inst) :=
  gen_witness_le_filteredGamma2 inst out Γ hz hfilter

/-- The constant-coordinate instance: every query filter is the zero matrix. -/
def constInst : Fin 2 → Fin 2 → Fin 2 := fun _ _ => 0

/-- **The degenerate domain of the general-alphabet source values.**  On the
constant-coordinate instance the source's ratio is the printed `⊤`
("unconstrained coordinate") limit, *not* the Real `x / 0 = 0` reading. -/
theorem degenerate_top :
    advPmWitnessValue constInst (cutWitness (X := (Fin 2)) 0 1) = ⊤ := by
  refine gen_degenerate_witness_value_top constInst (cutWitness (X := (Fin 2)) 0 1) ?_ ?_
  · exact cutWitness_ne_zero (g := fun x => (x : Fin 2) == 1) 0 1 (by decide)
  · have hz : ∀ j, genAdvFilter constInst (cutWitness (X := (Fin 2)) 0 1) j = 0 := by
      intro j
      exact genAdvFilter_cutWitness_zero constInst 0 1 j rfl
    unfold maxFilterNorm
    refine le_antisymm (ciSup_le fun j => ?_) ?_
    · rw [hz j]
      simp
    · exact le_trans (by rw [hz 0]; simp)
        (Qatlib.Concepts.AdversaryBounds.AdvDuality.genAdvFilter_le_maxFilterNorm constInst
          (cutWitness (X := (Fin 2)) 0 1) 0)

/-! ## The loss-tagged execution model -/

/-- A concrete adaptive program on the phase-oracle register: it accepts
immediately, without any query. -/
def prog : ObservedCircuit ((Fin 1 × Fin 2) × Fin 1) := .halt true

/-- The normalized input state of the program. -/
def psi : Qatlib.Foundations.PureStateMath.QState ((Fin 1 × Fin 2) × Fin 1) :=
  fun p => if p = ((0, 0), 0) then 1 else 0

/-- Verifies the `psi_normalized` regression under its original hypotheses. -/
theorem psi_normalized : Qatlib.Foundations.PureStateMath.Normalized psi := by
  unfold Qatlib.Foundations.PureStateMath.Normalized
  rw [Finset.sum_eq_single ((0, 0), 0)]
  · simp [psi]
  · intro b hb
    simp [psi]
  · simp [psi]

/-- A concrete **loss-tagged decoding**: the program always reports the loss
tag and never a genuine answer. -/
def alwaysLose : Bool → List (ℕ × ℕ) → LossTagged Bool := fun _ _ => .inr .lost

/-- The phase oracle of the instance is unitary. -/
theorem oracle_unitary : phaseOracle (fun _ => (0 : Fin 2)) ∈
    Matrix.unitaryGroup ((Fin 1 × Fin 2) × Fin 1) ℂ :=
  Qatlib.Concepts.AdversaryBounds.AdvDuality.phaseOracle_unitary (W := (Fin 1)) (fun _ => (0 : Fin 2))

/-- **The loss tag deletes no mass.**  On the concrete program the whole
conserved weight is carried by the loss branch, and the genuine-answer part is
empty: post-selecting the loss away would have to renormalize, which the
source's execution model does not do. -/
theorem loss_keeps_all_mass :
    observedEventMass (phaseOracle (fun _ => (0 : Fin 2))) prog psi
        (lossTagLossEvent alwaysLose) = 1 ∧
      observedEventMass (phaseOracle (fun _ => (0 : Fin 2))) prog psi
        (lossTagAnyAnswerEvent alwaysLose) = 0 := by
  constructor
  · simp [observedEventMass, observedTraces, prog, alwaysLose, lossTagLossEvent, branchMass,
      Qatlib.Foundations.PureStateMath.measureProb_univ psi_normalized]
  · simp [observedEventMass, observedTraces, prog, alwaysLose, lossTagAnyAnswerEvent]

/-- **The loss branch and the genuine-answer branch exhaust the conserved
weight** of the concrete program. -/
theorem no_deletion :
    observedEventMass (phaseOracle (fun _ => (0 : Fin 2))) prog psi
        (lossTagAnyAnswerEvent alwaysLose) +
      observedEventMass (phaseOracle (fun _ => (0 : Fin 2))) prog psi
        (lossTagLossEvent alwaysLose) = 1 :=
  lossTag_no_deletion (phaseOracle (fun _ => (0 : Fin 2))) oracle_unitary prog
    (by simp [observedWellFormed, prog]) psi psi_normalized alwaysLose

/-- **The loss mass is bounded by the failure budget.**  On the concrete
program the loss mass is one, so the budget must be at least one. -/
theorem loss_mass_le :
    observedEventMass (phaseOracle (fun _ => (0 : Fin 2))) prog psi
        (lossTagLossEvent alwaysLose) ≤ 1 := by
  refine lossTag_loss_mass_le (phaseOracle (fun _ => (0 : Fin 2))) oracle_unitary prog
    (by simp [observedWellFormed, prog]) psi psi_normalized alwaysLose false 1 ?_
  simp [lossTagSuccessMass, observedEventMass, observedTraces, prog, alwaysLose, lossTagAnswerEvent]

/-- **The finite query truncation of the concrete program is lossy but
conserving.**  The truncated program still carries the whole input weight, and
the query tail of the original program is bounded by its expected query cost
divided by the threshold. -/
theorem truncation :
    (observedEventMass (phaseOracle (input := fun _ => (0 : Fin 2))) prog psi
        (fun t => decide (1 ≤ t.queries)) ≤
        expectedObservedQueries (phaseOracle (input := fun _ => (0 : Fin 2))) prog psi / (1 : ℕ)) ∧
      (observedEventMass (phaseOracle (input := fun _ => (0 : Fin 2)))
        (truncateObservedQueries prog 1) psi (fun _ => true) = 1) := by
  refine ⟨observedQueries_tail_le (phaseOracle (fun _ => (0 : Fin 2))) prog psi
      (K := 1) (by decide), ?_⟩
  refine clause21_truncation_conserves_weight (phaseOracle (fun _ => (0 : Fin 2)))
    oracle_unitary prog psi psi_normalized 1 ?_
  simp [observedWellFormed, prog, truncateObservedQueries]

/-! ## The loss-tagged general instrument execution -/

/-- The oracle of the instrument instance: the identity on a two-level
register, which is unitary. -/
def instOracle : Qatlib.Foundations.PureStateMath.Operator 2 := 1

/-- The oracle of the instrument instance is unitary. -/
theorem instOracle_unitary : instOracle ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hdef : instOracle = 1 := rfl
  rw [hdef, Matrix.mem_unitaryGroup_iff']
  simp

/-- **A concrete general Kraus / instrument program**: a computational-basis
measurement — an actual CP/TP instrument node — followed by a halt. -/
def instCircuit : InstrumentCircuit 2 :=
  .instrument 2 (Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument (D := 2)) (fun _ => .halt true)

/-- The concrete instrument program is well formed. -/
theorem instCircuit_wellFormed : instrumentCircuitWellFormed instCircuit := by
  simp [instrumentCircuitWellFormed, instCircuit]

/-- **A concrete general instrument program that pays one query.** -/
def instCircuitQuery : InstrumentCircuit 2 :=
  .step .query (.halt true)

/-- The concrete query-paying instrument program is well formed. -/
theorem instCircuitQuery_wellFormed : instrumentCircuitWellFormed instCircuitQuery := by
  simp [instrumentCircuitWellFormed, instCircuitQuery]

/-- The normalized input state of the instrument execution. -/
def instPsi : Qatlib.Foundations.PureStateMath.QState (Fin 2) := Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)

/-- The input state of the instrument execution is normalized. -/
theorem instPsi_normalized : Qatlib.Foundations.PureStateMath.Normalized instPsi := by
  unfold Qatlib.Foundations.PureStateMath.Normalized
  rw [Finset.sum_eq_single (0 : Fin 2)]
  · show ‖Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2) 0‖ ^ 2 = 1
    rw [Qatlib.Foundations.PureStateMath.ket_apply]
    simp
  · intro b hb hne
    show ‖Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2) b‖ ^ 2 = 0
    rw [Qatlib.Foundations.PureStateMath.ket_apply]
    simp [hne]
  · simp

/-- The density input of the instrument execution. -/
def instRho : Qatlib.Foundations.PureStateMath.Operator 2 := Qatlib.Foundations.PureStateMath.Reflection.outerProduct instPsi

/-- The trace of the density input is one. -/
theorem instRho_trace : Matrix.trace instRho = 1 := by
  have h := Qatlib.Foundations.PureStateMath.BornBridge.trace_outerProduct instPsi
  rw [instPsi_normalized] at h
  rw [instRho]
  simp at h
  exact h

/-- The density input of the instrument execution is a density operator. -/
theorem instRho_density : Qatlib.Foundations.PureStateMath.IsDensityOperator instRho := by
  constructor
  · exact Qatlib.Foundations.PureStateMath.BornBridge.outerProduct_posSemidef instPsi
  · exact instRho_trace

/-- A **loss-tagged decoding** of the instrument execution: it always reports
the loss tag and never a genuine answer. -/
def alwaysLoseInst : InstrumentLossDecode Bool := fun _ _ => .inr .lost

/-- **The native instrument execution conserves the trace of its input.** -/
theorem instrument_total_mass_regression :
    instrumentTotalMass instOracle instCircuit instRho
      = (Matrix.trace instRho).re :=
  instrument_total_mass instOracle instOracle_unitary instCircuit instCircuit_wellFormed instRho

/-- **The loss tag deletes no mass on the general instrument execution.**  The
genuine-answer part and the loss part exhaust the whole weight of the
instrument execution; the loss is retained, not deleted by post-selection. -/
theorem instrument_no_deletion :
    instrumentLossTagAnyAnswerMass instOracle instCircuit instRho alwaysLoseInst
      + instrumentLossTagLossMass instOracle instCircuit instRho alwaysLoseInst
        = instrumentTotalMass instOracle instCircuit instRho :=
  instrument_lossTag_no_deletion instOracle instCircuit instRho alwaysLoseInst

/-- **The whole weight of the instrument execution is conserved.** -/
theorem instrument_total_mass_one :
    instrumentTotalMass instOracle instCircuit instRho = 1 := by
  rw [instrument_total_mass_regression]
  show (Matrix.trace instRho).re = 1
  rw [instRho_trace]
  simp

/-- **The loss mass of the general instrument execution is bounded by the
failure budget.** -/
theorem instrument_loss_mass_le :
    instrumentLossTagLossMass instOracle instCircuit instRho alwaysLoseInst ≤ 1 := by
  have htotal : instrumentTotalMass instOracle instCircuit instRho = 1 :=
    instrument_total_mass_one
  have hsum := instrument_no_deletion
  rw [htotal] at hsum
  have hno : instrumentLossTagAnyAnswerMass instOracle instCircuit instRho alwaysLoseInst = 0 := by
    simp [instrumentLossTagAnyAnswerMass, instrumentCircuitEventMass,
      instrumentLossTagAnyAnswerEvent, alwaysLoseInst]
  rw [hno] at hsum
  linarith

/-- **The queries paid on the lost runs of the general instrument execution are
charged**: the query-paying instrument program pays for its query even though
every one of its runs is lost. -/
theorem instrument_loss_queries :
    instrumentLossTagLossQueryCost instOracle instCircuitQuery instRho alwaysLoseInst
      ≤ instrumentCircuitExpectedQueries instOracle instCircuitQuery instRho :=
  instrument_lossTag_loss_queries_le_expected instOracle instCircuitQuery instRho
    (Qatlib.Foundations.PureStateMath.BornBridge.outerProduct_posSemidef instPsi) alwaysLoseInst

/-- **The truncation of a general instrument program is lossy.** -/
theorem instrument_truncation :
    (instrumentQueryTailMass instOracle instCircuitQuery instRho 1
        ≤ instrumentCircuitExpectedQueries instOracle instCircuitQuery instRho / (1 : ℕ)) ∧
      (instrumentCircuitEventMass instOracle instCircuitQuery instRho
          (instrumentLossTagAnyAnswerEvent alwaysLoseInst)
          - instrumentCircuitExpectedQueries instOracle instCircuitQuery instRho / (2 : ℕ)
        ≤ instrumentCircuitEventMass instOracle (truncateInstrumentQueries instCircuitQuery 1)
          instRho (instrumentLossTagAnyAnswerEvent alwaysLoseInst)) := by
  have hpsd : instRho.PosSemidef := Qatlib.Foundations.PureStateMath.BornBridge.outerProduct_posSemidef instPsi
  exact ⟨instrumentQueryTail_le_expected instOracle instCircuitQuery instRho hpsd 1
      (by decide), instrument_event_sub_expected_le_truncate instOracle instCircuitQuery
        instRho hpsd 1 (instrumentLossTagAnyAnswerEvent alwaysLoseInst)⟩

/-! ## The certified cost of the effective witness -/

/-- The query cost of each coordinate of the concrete instance. -/
def instBeta : Fin 2 → ℝ≥0∞ := fun j => if j = 0 then 3 else 7

/-- **The certified cost of the concrete pair is at most the cost of its
separating coordinate.** -/
theorem certified_cost_le :
    certifiedCutCost inst instBeta 0 1 ≤ (instBeta 0).toReal :=
  certifiedCutCost_le_of_separating inst instBeta 0 1 0 (by decide)

/-- **The certified cost of the concrete pair is attained at a separating
coordinate.** -/
theorem certified_cost_attained :
    ∃ j, inst 0 j ≠ inst 1 j ∧ (instBeta j).toReal = certifiedCutCost inst instBeta 0 1 :=
  certifiedCutCost_attained inst instBeta 0 1 inst_separates

/-- **The effective certificate search of the concrete instance returns a
cross-output pair.** -/
theorem effective_search :
    ∃ x y, out x ≠ out y ∧ certifiedCutCost inst instBeta x y
      = effectiveCertifiedValue inst out instBeta :=
  effectiveCertifiedValue_attained inst out instBeta ⟨0, 1, out_ne⟩

/-- **Every cross-output pair of the concrete instance is certified below the
search's value.** -/
theorem effective_bound :
    certifiedCutCost inst instBeta 0 1 ≤ effectiveCertifiedValue inst out instBeta :=
  effectiveCertifiedValue_ge_of_pair inst out instBeta 0 1 out_ne

/-- **The endpoint with the query cost of the certificate.** -/
theorem certified_cost_endpoint :
    (∃ j, inst 0 j ≠ inst 1 j ∧ (instBeta j).toReal ≥ certifiedCutCost inst instBeta 0 1) ∧
      certifiedCutCost inst instBeta 0 1 ≤ effectiveCertifiedValue inst out instBeta ∧
      ENNReal.ofReal 1 ≤ advPmValue inst out :=
  clause18_effective_certificate_cost_endpoint inst out instBeta 0 1 out_ne inst_separates

/-! ## The named loss-tagged masses of the observed program -/

/-- **The named masses of the concrete observed program.**  The construction's mass
vocabulary is the one the theorems consume: the genuine-answer part is empty
and the loss part carries the whole conserved weight. -/
theorem named_masses :
    lossTagAnyAnswerMass (phaseOracle (fun _ => (0 : Fin 2))) prog psi alwaysLose = 0 ∧
      lossTagLossMass (phaseOracle (fun _ => (0 : Fin 2))) prog psi alwaysLose = 1 ∧
      lossTagSuccessMass (phaseOracle (fun _ => (0 : Fin 2))) prog psi alwaysLose false = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [lossTagAnyAnswerMass, observedEventMass, observedTraces, prog, alwaysLose,
      lossTagAnyAnswerEvent]
  · simp [lossTagLossMass, observedEventMass, observedTraces, prog, alwaysLose,
      lossTagLossEvent, branchMass, Qatlib.Foundations.PureStateMath.measureProb_univ psi_normalized]
  · have h : lossTagSuccessMass (phaseOracle (fun _ => (0 : Fin 2))) prog psi alwaysLose false
        = observedEventMass (phaseOracle (fun _ => (0 : Fin 2))) prog psi
          (lossTagAnswerEvent alwaysLose false) := rfl
    rw [h]
    simp [observedEventMass, observedTraces, prog, alwaysLose, lossTagAnswerEvent]

/-- **The queries paid on the lost runs of the concrete observed program.** -/
theorem loss_query_cost :
    lossTagLossQueryCost (phaseOracle (fun _ => (0 : Fin 2))) prog psi alwaysLose = 0 ∧
      lossTagLossQueryCost (phaseOracle (fun _ => (0 : Fin 2))) prog psi alwaysLose
        ≤ expectedObservedQueries (phaseOracle (fun _ => (0 : Fin 2))) prog psi := by
  refine ⟨?_, lossTag_loss_queries_le_expected _ _ _ _⟩
  simp [lossTagLossQueryCost, observedTraces, prog, alwaysLose, lossTagLossEvent, branchMass]

end GeneralAdversaryFixtures

end

end QatlibTests.GeneralAdversaryCoreRegression
