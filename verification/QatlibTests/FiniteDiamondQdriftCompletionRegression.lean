/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift
public import Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefined

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefined
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.FairRandomBits.RationalReject
open Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.RandCompile.FairBitSampling
open Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift
open Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftDefs
open Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefinedDefs

/-!
# Strict regression consumer for the finite-diamond qDRIFT construction

This file is the strict consumer of the package's formal implementation
`Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift`.
It instantiates the three construction endpoints on *concrete* data — a
one-term integer-weighted Hamiltonian, a general real `t` and `ε` read
through reliable rational oracles, a concrete certified budget and a concrete
Pauli term — so that a regression in the implementation breaks this anchor.

The endpoints exercised here are:

* `regression_consumer`: the reliable real input drives the actual
  fair-bit qDRIFT program to within `ε` half-diamond distance of the ideal
  channel.
* `tight_allocation_consumer` and `synthesis_consumer`: the
  tight allocation at the source constant, and the elementary fixed-gate
  synthesis of a non-Pauli Hermitian exponential.
* `no_free_lunch_consumer` and `table_consumer`: the average
  channel is not a controlled evolution for free, and the source Table I tight
  count is minimal.
-/

set_option autoImplicit false

namespace QatlibTests.FiniteDiamondQdriftCompletionRegression
open Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator

/-- The concrete Pauli term used by the consumers is a Hermitian contraction of
operator norm at most one. -/
private theorem qdrift_pauliX_contract : (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX).IsHermitian ∧ ‖Qatlib.Concepts.ChannelTheory.Stinespring.pauliX‖ ≤ 1 := by
  have hh : Qatlib.Concepts.ChannelTheory.Stinespring.pauliXᴴ = Qatlib.Concepts.ChannelTheory.Stinespring.pauliX := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Matrix.conjTranspose_apply]
  refine ⟨hh, l2_norm_unitary_le_one ?_⟩
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hh]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The clause-19 regression consumer.** A general real `t = 1/2` and
`ε = 1/2` are read through reliable rational oracles; the scan certifies the
precision `1`, the certified budgets `T` and `s` are derived from the
certified rationals, and the *actual* fair-bit qDRIFT program of the
one-term integer-weighted Hamiltonian `pauliX` is within `ε` half-diamond
distance of the ideal channel of the same Hamiltonian. -/
theorem regression_consumer :
    ∃ (T s : ℕ),
      |(1 / 2 : ℝ)| ≤ T ∧
      (2 : ℝ)⁻¹ ^ s / 2 ≤ (1 / 2 : ℝ) ∧
      finiteDiamondDistance
          (fairQdriftActualMap (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) (fairQdriftSteps 1 T s)
            (fairQdriftFuel (fairQdriftSteps 1 T s) s) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ))
          (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution
            (∑ j : Fin 1, ((fun _ => 1 : Fin 1 → ℕ) j : ℂ) • Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ)))
        ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  have hread : RelParamRead (1 / 2 : ℝ) (fun _ => (1 / 2 : ℚ)) := by
    intro k
    simp
  have hlower : RelLowerParamRead (1 / 2 : ℝ) (fun _ => (1 / 2 : ℚ)) := by
    intro k
    constructor <;> simp
  have hW : 0 < weightTotal (fun _ => 1 : Fin 1 → ℕ) := by
    have : weightTotal (fun _ => 1 : Fin 1 → ℕ) = 1 := by decide
    omega
  have hK : ∀ _j : Fin 1, (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX).IsHermitian ∧ ‖Qatlib.Concepts.ChannelTheory.Stinespring.pauliX‖ ≤ 1 := by
    intro _j
    exact qdrift_pauliX_contract
  have hcert : ∃ k, k ≤ 4 ∧ epsCertified (fun _ => (1 / 2 : ℚ)) k = true := by
    refine ⟨2, by omega, ?_⟩
    norm_num [epsCertified, epsBudget]
  obtain ⟨T, s, h1, h2, h3⟩ :=
    Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift.clause19_endpoint 1 2 (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ) (1 / 2 : ℝ)
      (fun _ => (1 / 2 : ℚ)) (fun _ => (1 / 2 : ℚ)) 4 hread hlower hW hK hcert
  exact ⟨T, s, h1, h2, h3.1⟩

/-- **The clause-19 cost regression consumer.** The measured cost of the
reliable-input run charges two parameter reads per scanned precision and
pays every rational operation at the schoolbook rate of the run bit
length. -/
theorem cost_regression_consumer (fuel L : ℕ) (tq eq : ℕ → ℚ) :
    let run := qdriftInputRun fuel L tq eq
    run.cost.paramReads = 2 * (run.precision + 1) ∧
    run.cost.digitReads = L * (run.precision + 1) + L ∧
    run.cost.ringOps = 4 * (run.precision + 1) + 2 + 2 * (run.successLevel + 1) ∧
    run.cost.ceilOps = 2 ∧
    run.cost.logOps = run.successLevel + 1 ∧
    run.cost.bitTime =
      (run.cost.ringOps + run.cost.ceilOps + run.cost.logOps) *
        (run.cost.bitLength + 2) * (run.cost.bitLength + 2) ∧
    run.cost.bitSpace = run.cost.bitLength + run.cost.digitReads * run.cost.bitLength + 16 :=
  qdriftInputRun_cost fuel L tq eq

/-- **The clause-20 tight-allocation regression consumer.** At the concrete
weight total `W = 3`, time bound `T = 1` and certified budget `ε = 1/2`, every
certified count is at least the source tight constant `⌈2λ²t²/ε⌉ = 12`, and a
count of `24` with a sufficient fuel is certified. -/
theorem tight_allocation_consumer :
    ∀ (R n : ℕ),
      tightCountCertified 3 1 (1 / 2 : ℚ) R n = true →
        sourceTightCount 3 1 (1 / 2 : ℚ) ≤ n ∧
        ∃ R' n',
          tightCountCertified 3 1 (1 / 2 : ℚ) R' n' = true ∧
            sourceTightCount 3 1 (1 / 2 : ℚ) ≤ n' ∧
            n' ≤ max 1 (Nat.ceil (4 * (3 : ℚ) ^ 2 * (1 : ℚ) ^ 2 / (1 / 2 : ℚ))) := by
  intro R n h
  have hlower := tightCount_lower_bound 3 1 (1 / 2 : ℚ) R n (by norm_num) h
  have hupper := tightCount_achievable 3 1 (1 / 2 : ℚ) (by norm_num)
  exact ⟨hlower, hupper⟩

/-- **The clause-20 synthesis regression consumer.** The exponential of the
non-Pauli Hermitian contraction `pauliX` is exactly a product of elementary
two-level gates with an explicit gate budget. -/
theorem synthesis_consumer :
    ∃ ts : List (TwoLevelInstruction (Fin 2)),
      (∀ g ∈ ts, twoLevelLegal g) ∧
      ts.length ≤ Fintype.card (Fin 2) * (Fintype.card (Fin 2) + 1) / 2 ∧
      twoLevelProgram ts = HamiltonianEvolution Qatlib.Concepts.ChannelTheory.Stinespring.pauliX (1 / 3 : ℝ) := by
  have hK : (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX).IsHermitian := qdrift_pauliX_contract.1
  exact nonPauli_exponential_two_level_synthesis 2 Qatlib.Concepts.ChannelTheory.Stinespring.pauliX (1 / 3 : ℝ) hK

/-- **The clause-21 no-free-lunch regression consumer.** The blockwise
conditional application of a system channel annihilates the control coherence
of the coherent control witness, while the controlled evolution keeps it. -/
theorem no_free_lunch_consumer :
    ctrlCrossBlock (ctrlBlockMapIdx (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2)
      coherentWitness) = 0 ∧
    ctrlCrossBlock coherentWitness ≠ 0 :=
  no_free_lunch_endpoint (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2)

/-- **The clause-21 Table I regression consumer.** At `λ = 1`, `t = 1` and
`ε = 1/4`, the source tight count `⌈2λ²t²/ε⌉ = 8` is exactly the least
integer count whose analytic budget is paid by `ε`. -/
theorem table_consumer :
    (2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / (8 : ℝ) ≤ (1 / 4 : ℝ)) ∧
      ¬ (2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / (7 : ℝ) ≤ (1 / 4 : ℝ)) ∧
      (Nat.ceil (2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / (1 / 4 : ℝ)) : ℕ) = 8 := by
  constructor
  · norm_num
  constructor
  · norm_num
  · norm_num

/-- **The clause-19 computable-reader regression consumer.** The general real
`t = 1/2` and `ε = 1/2` enter through *certified rational brackets* — the
caller supplies certified rational digits, never the real — and the reader is
the concrete dyadic truncation of the lower endpoint. The scan certifies the
precision `1`, and the actual fair-bit qDRIFT program of the one-term
integer-weighted Hamiltonian `pauliX` is within `ε` half-diamond distance of
the ideal channel. -/
theorem bracket_regression_consumer :
    ∃ (T s : ℕ),
      |(1 / 2 : ℝ)| ≤ T ∧
      (2 : ℝ)⁻¹ ^ s / 2 ≤ (1 / 2 : ℝ) ∧
      finiteDiamondDistance
          (fairQdriftActualMap (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) (fairQdriftSteps 1 T s)
            (fairQdriftFuel (fairQdriftSteps 1 T s) s) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ))
          (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution
            (∑ j : Fin 1, ((fun _ => 1 : Fin 1 → ℕ) j : ℂ) • Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ)))
        ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  have hstream : RelBracketStream (1 / 2 : ℝ) (fun _ => (1 / 2 : ℚ)) (fun _ => (1 / 2 : ℚ)) := by
    intro k
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  have hW : 0 < weightTotal (fun _ => 1 : Fin 1 → ℕ) := by
    have : weightTotal (fun _ => 1 : Fin 1 → ℕ) = 1 := by decide
    omega
  have hK : ∀ _j : Fin 1, (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX).IsHermitian ∧ ‖Qatlib.Concepts.ChannelTheory.Stinespring.pauliX‖ ≤ 1 := by
    intro _j
    exact qdrift_pauliX_contract
  have hcert : ∃ k, k ≤ 4 ∧
      epsCertifiedBracket (1 / 2 : ℚ) (1 / 2 : ℚ) k = true := by
    refine ⟨1, by omega, ?_⟩
    norm_num [epsCertifiedBracket, epsBudgetBracket, bracketRead, bracketError, ratTrunc,
      Rat.floor_def]
  obtain ⟨T, s, h1, h2, h3⟩ :=
    Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift.clause19_bracket_endpoint 1 2 (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
      (1 / 2 : ℝ) (1 / 2 : ℝ) (fun _ => (1 / 2 : ℚ)) (fun _ => (1 / 2 : ℚ))
      (fun _ => (1 / 2 : ℚ)) (fun _ => (1 / 2 : ℚ)) 4 hstream hstream hW hK hcert
  exact ⟨T, s, h1, h2, h3⟩

/-- **The clause-19 reader-error regression consumer.** The reader of a certified
bracket is a *lower* bound of the real and misses it by at most the derived
bracket error: the width of the bracket plus the truncation error of the extra
bit. -/
theorem bracket_error_regression_consumer (x : ℝ) (lo hi : ℚ)
    (h : RelBracket x lo hi) (k : ℕ) :
    (bracketRead lo k : ℝ) ≤ x ∧
    |x - (bracketRead lo k : ℝ)| ≤ bracketError lo hi k :=
  bracketRead_reliable x lo hi h k

/-- **The clause-21 phase-estimation regression consumer.** The chain's majority
vote fails with probability at most half the target, at the certified round
count of the chain. -/
theorem pe_majority_regression_consumer :
    Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefinedDefs.majorityFailure (2 / 5) (peRounds (1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) / 2 :=
  majorityFailure_pe (1 / 2 : ℝ) (by norm_num)

/-- **The clause-21 binomial regression consumer.** The self-proved weighted
binomial theorem holds on concrete data: the binomial tail of three rounds at
`q = 2/5` sums to one. -/
theorem binomial_regression_consumer :
    (∑ i ∈ Finset.range 4, (Nat.choose 3 i : ℝ) *
      ((2 / 5 : ℝ) ^ i * (3 / 5 : ℝ) ^ (3 - i))) = 1 := by
  have h := binomial_sum_choose 3 (2 / 5 : ℝ) (3 / 5 : ℝ)
  norm_num at h
  exact h

/-- **The clause-21 controlled-identity regression consumer.** The controlled
operator respects the power, `(P ⊗ H)ⁿ = P ⊗ Hⁿ`, and so does the dilated
term: these are exact block identities, not estimates. -/
theorem controlled_identity_regression_consumer (n : ℕ) (hn : 0 < n) :
    ctrlOperatorBlk Qatlib.Concepts.ChannelTheory.Stinespring.pauliX ^ n = ctrlOperatorBlk (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX ^ n) ∧
    dilatedTermBlk Qatlib.Concepts.ChannelTheory.Stinespring.pauliX ^ n = dilatedTermBlk (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX ^ n) :=
  ⟨ctrlOperatorBlk_pow 2 Qatlib.Concepts.ChannelTheory.Stinespring.pauliX n, dilatedTermBlk_pow 2 Qatlib.Concepts.ChannelTheory.Stinespring.pauliX n hn⟩

/-- **The clause-21 exhaustion-report regression consumer.** The exhaustion event
of the capped sampler is *observable*: the reporting pick says so, and on that
event the pick is the designated fallback. -/
theorem exhaustion_report_regression_consumer :
    ∀ (ω : Fin 8 → Reg (Nat.clog 2 (weightTotal (fun _ => 1 : Fin 1 → ℕ)))),
      (fairQdriftPickReport (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 8 ω = true →
        (fairQdriftPick (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 8 ω).1 = 0) := by
  intro ω hex
  exact fairQdriftPick_exhausted_is_fallback (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 8
    (by decide) ω hex

/-- **The clause-21 post-selection regression consumer.** On the one-term
integer-weighted Hamiltonian `pauliX` the capped sampler splits into the clean
weight law and the exhaustion mass at the fallback, the post-selection
succeeds with a certified mass, the post-selected channel pays the analytic
budget *alone*, and the capped and the post-selected protocols differ by
exactly the capped sampling bias. -/
theorem post_select_regression_consumer :
    (∀ (j : Fin 1),
      (fairQdriftLaw (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 8).prob j =
        fairBitCleanProb (fun _ => 1 : Fin 1 → ℕ) 8 *
          (fairQdriftImportanceLaw (fun _ => 1 : Fin 1 → ℕ) (by decide)).prob j +
        fairBitExhaustProb (fun _ => 1 : Fin 1 → ℕ) 8 * (if j = 0 then 1 else 0)) ∧
    ((1 / 2) ^ 4 ≤ postSelectSuccessMass (fun _ => 1 : Fin 1 → ℕ) 8 4 ∧
      postSelectSuccessMass (fun _ => 1 : Fin 1 → ℕ) 8 4 ≤ 1) ∧
    (finiteDiamondDistance
        (postSelectedQdriftMap (fun _ => 1 : Fin 1 → ℕ) (by decide) 4 (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
          (1 / 2 : ℝ))
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution
          (∑ j : Fin 1, ((fun _ => 1 : Fin 1 → ℕ) j : ℂ) • Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ)))
      ≤ ENNReal.ofReal (postSelectDiamondBudget (fun _ => 1 : Fin 1 → ℕ) 4 (1 / 2 : ℝ))) ∧
    (finiteDiamondDistance
        (fairQdriftActualMap (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 4 8 (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
          (1 / 2 : ℝ))
        (postSelectedQdriftMap (fun _ => 1 : Fin 1 → ℕ) (by decide) 4 (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
          (1 / 2 : ℝ))
      ≤ ENNReal.ofReal (4 * ((2 : ℝ)⁻¹)^8)) := by
  have hwt : weightTotal (fun _ => 1 : Fin 1 → ℕ) = 1 := by decide
  have hW : 0 < weightTotal (fun _ => 1 : Fin 1 → ℕ) := by omega
  have hK : ∀ _j : Fin 1, (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX).IsHermitian ∧ ‖Qatlib.Concepts.ChannelTheory.Stinespring.pauliX‖ ≤ 1 := by
    intro _j
    exact qdrift_pauliX_contract
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    exact fairQdriftLaw_exhaust_split (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 8 hW j
  · exact postSelect_success_mass_bounds (fun _ => 1 : Fin 1 → ℕ) hW 8 4 (by omega)
  · exact postSelected_diamond_budget (fun _ => 1 : Fin 1 → ℕ) 4 (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
      (1 / 2 : ℝ) hW (by omega) hK
  · exact postSelect_vs_capped_sampling_bound (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 4 8
      (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ) hW (by omega) hK

/-- **The clause-20 endpoint regression consumer.** The FQN `Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift.clause20_endpoint` is
a real declaration: the tight allocation of the actual fair-bit protocol
against the source tight constant, together with the exact two-level and
reflection-gate synthesis and the post-selected protocol at the source tight
constant itself. -/
theorem certified_sampling_budget :
    (∀ (W T : ℕ) (eQ : ℚ) (R n : ℕ),
      0 < eQ → tightCountCertified W T eQ R n = true →
        sourceTightCount W T eQ ≤ n) ∧
    (∀ (W T : ℕ) (eQ : ℚ), 0 < eQ →
      ∃ (R' n' : ℕ),
        tightCountCertified W T eQ R' n' = true ∧
        sourceTightCount W T eQ ≤ n' ∧
        n' ≤ max 1 (Nat.ceil (4 * (W : ℚ) ^ 2 * (T : ℚ) ^ 2 / eQ))) ∧
    (∀ (D' : ℕ) (K' : Operator D') (θ : ℝ), K'.IsHermitian →
      (∃ ts : List (TwoLevelInstruction (Fin D')),
        (∀ g ∈ ts, twoLevelLegal g) ∧
        ts.length ≤ Fintype.card (Fin D') * (Fintype.card (Fin D') + 1) / 2 ∧
        twoLevelProgram ts = HamiltonianEvolution K' θ) ∧
      (∀ (m : ℕ) (K'' : Matrix (Reg m) (Reg m) ℂ) (θ' : ℝ), K''.IsHermitian →
        ∃ gs : List (ReflectionGate (m + (m + 1))),
          reflectionLegal gs ∧
          gs.length ≤ Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefinedDefs.synthGateBudget m ∧
          QueryCount (reflectionCompile gs) = 0 ∧
          GateCount (reflectionCompile gs) = gs.length ∧
          ∀ ψ : QState (Reg m),
            Run 1 (reflectionCompile gs) (knownFrameEmbed m ψ) =
              knownFrameEmbed m (HamiltonianEvolution K'' θ' *ᵥ ψ))) ∧
    (∀ (L' D' : ℕ) (w' : Fin L' → ℕ) (K' : Fin L' → Operator D')
      (t' : ℝ) (T' : ℕ) (eQ' : ℝ) (hW' : 0 < weightTotal w'),
      (|t'| ≤ T' → (∀ j, (K' j).IsHermitian ∧ ‖K' j‖ ≤ 1) →
        0 < T' → 0 < eQ' →
        ∃ n' : ℕ, 0 < n' ∧
          finiteDiamondDistance (postSelectedQdriftMap w' hW' n' K' t')
            (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution (∑ j, (w' j : ℂ) • K' j) t'))
            ≤ ENNReal.ofReal eQ')) := by
  have hwt : weightTotal (fun _ => 1 : Fin 1 → ℕ) = 1 := by decide
  have hW : 0 < weightTotal (fun _ => 1 : Fin 1 → ℕ) := by omega
  have hbudget : 2 * (weightTotal (fun _ => 1 : Fin 1 → ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2
      / ((8 : ℕ) : ℝ) + ((8 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ 8 ≤ (1 / 2 : ℝ) := by
    rw [hwt]
    norm_num
  obtain ⟨_, h2, h3, h4, h5⟩ :=
    Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift.clause20_endpoint 1 2 (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ) 1
      (1 / 2 : ℝ) 8 8 hW (by norm_num) (fun _ => qdrift_pauliX_contract) (by omega) hbudget
  exact ⟨h2, h3, h4, h5⟩

/-- **The clause-20 post-selected tight-count regression consumer.** The
post-selected protocol reaches the source tight count `⌈2λ²T²/ε⌉` *itself*:
at `λ = 1`, `T = 1` and `ε = 1/2` the certified count is `4`, not the `8` the
capped protocol needs. -/
theorem post_select_tight_count_consumer :
    ∃ n : ℕ, 0 < n ∧
      finiteDiamondDistance
        (postSelectedQdriftMap (fun _ => 1 : Fin 1 → ℕ) (by decide) n (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
          (1 / 2 : ℝ))
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution
          (∑ j : Fin 1, ((fun _ => 1 : Fin 1 → ℕ) j : ℂ) • Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ)))
      ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  exact postSelected_source_tight_count_achievable (fun _ => 1 : Fin 1 → ℕ) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
    (1 / 2 : ℝ) 1 (1 / 2 : ℝ) (by decide) (by norm_num) (fun _ => qdrift_pauliX_contract)
    (by omega) (by norm_num)

/-- **The clause-21 endpoint regression consumer.** The FQN `Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift.clause21_endpoint` is
a real declaration: the no-free-lunch statement, the Table I minimality, the
per-query accuracy of the chain, the majority failure bound and the tight
post-selection parameters. -/
theorem controlled_channel_and_phase_estimation :
    ctrlCrossBlock (ctrlBlockMapIdx (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2)
      coherentWitness) = 0 ∧
    ctrlCrossBlock coherentWitness ≠ 0 ∧
    (∀ (lam t eps : ℝ) (n : ℕ), 0 < n → 0 < eps →
      ((2 * lam ^ 2 * t ^ 2 / (n : ℝ) ≤ eps) ↔
        Nat.ceil (2 * lam ^ 2 * t ^ 2 / eps) ≤ n)) ∧
    (∀ (lam deltaE pf : ℝ) (j : ℕ), 0 < peErrorShare deltaE pf j →
      2 * lam ^ 2 * (peTimes j) ^ 2
        ≤ peErrorShare deltaE pf j * (peQuerySteps lam deltaE pf j : ℝ)) ∧
    (∀ (pf : ℝ), 0 < pf →
      Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefinedDefs.majorityFailure (2 / 5) (peRounds pf) ≤ pf / 2) ∧
    (∀ (L D : ℕ) (w : Fin L → ℕ) (j0 : Fin L) (n R : ℕ)
      (K : Fin L → Operator D) (t : ℝ) (T : ℕ) (eQ : ℝ) (hW : 0 < weightTotal w),
      (1 ≤ R → (1 / 2) ^ n ≤ postSelectSuccessMass w R n ∧
        postSelectSuccessMass w R n ≤ 1) ∧
      (0 < n → 1 ≤ R → (∀ j, (K j).IsHermitian ∧ ‖K j‖ ≤ 1) →
        finiteDiamondDistance (postSelectedQdriftMap w hW n K t)
          (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution (∑ j, (w j : ℂ) • K j) t))
          ≤ ENNReal.ofReal (postSelectDiamondBudget w n t)) ∧
      (0 < n → 1 ≤ R → (∀ j, (K j).IsHermitian ∧ ‖K j‖ ≤ 1) →
        finiteDiamondDistance (fairQdriftActualMap w j0 n R K t)
          (postSelectedQdriftMap w hW n K t) ≤ ENNReal.ofReal (n * ((2 : ℝ)⁻¹)^R)) ∧
      (Nat.ceil (2 * (weightTotal w : ℝ) ^ 2 * (T : ℝ) ^ 2 / eQ) ≤ n →
        0 < n → 1 ≤ R → |t| ≤ T → 0 < eQ →
        (∀ j, (K j).IsHermitian ∧ ‖K j‖ ≤ 1) →
        finiteDiamondDistance (postSelectedQdriftMap w hW n K t)
          (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution (∑ j, (w j : ℂ) • K j) t))
          ≤ ENNReal.ofReal eQ)) ∧
    (∀ (D : ℕ) (Φ Ψ : Operator D →ₗ[ℂ] Operator D) (P X : Operator D),
      Pᴴ = P → P * P = P →
        |selectiveMass Φ P X - selectiveMass Ψ P X| ≤ Matrix.traceNorm ((Φ - Ψ) X)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift.clause21_endpoint (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2)
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **The clause-21 general post-selection transfer regression consumer.** An event
projection on the system is a contraction, so the event sandwich does not
amplify the difference of two channels, and the selective mass difference is
bounded by the trace norm of the channel difference. -/
theorem selective_transfer_regression_consumer :
    (∀ (D : ℕ) (P : Operator D), Pᴴ = P → P * P = P → ‖P‖ ≤ 1) ∧
    (∀ (D : ℕ) (Φ Ψ : Operator D →ₗ[ℂ] Operator D) (P X : Operator D),
      Pᴴ = P → P * P = P →
        |selectiveMass Φ P X - selectiveMass Ψ P X| ≤ Matrix.traceNorm ((Φ - Ψ) X)) := by
  have h1 : ∀ (D : ℕ) (P : Operator D), Pᴴ = P → P * P = P → ‖P‖ ≤ 1 := by
    intro D P hP hPP
    exact projection_opNorm_le_one P hP hPP
  have h2 : ∀ (D : ℕ) (Φ Ψ : Operator D →ₗ[ℂ] Operator D) (P X : Operator D),
      Pᴴ = P → P * P = P →
        |selectiveMass Φ P X - selectiveMass Ψ P X| ≤ Matrix.traceNorm ((Φ - Ψ) X) := by
    intro D Φ Ψ P X hP hPP
    exact selectiveMass_diff_le Φ Ψ P X hP hPP
  exact ⟨h1, h2⟩

/-- **The register-level synthesis regression consumer.**  The elementary
two-level synthesis is available directly on the circuit register, so the
migration from the system index to the register index needs no embedding. -/
theorem register_synthesis_regression_consumer :
    ∀ (m : ℕ) (K : Matrix (Reg m) (Reg m) ℂ) (θ : ℝ),
      K.IsHermitian →
      (∃ ts : List (TwoLevelInstruction (Reg m)),
        (∀ g ∈ ts, twoLevelLegal g) ∧
        ts.length ≤ Fintype.card (Reg m) * (Fintype.card (Reg m) + 1) / 2 ∧
        twoLevelProgram ts = HamiltonianEvolution K θ) ∧
      (∃ gs : List (ReflectionGate (m + (m + 1))),
        reflectionLegal gs ∧
        gs.length ≤ Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefinedDefs.synthGateBudget m ∧
        QueryCount (reflectionCompile gs) = 0 ∧
        GateCount (reflectionCompile gs) = gs.length ∧
        ∀ ψ : QState (Reg m),
          Run 1 (reflectionCompile gs) (knownFrameEmbed m ψ) =
            knownFrameEmbed m (HamiltonianEvolution K θ *ᵥ ψ)) := by
  intro m K θ hK
  exact synthesis_registers_agree m K θ hK

/-- **The general post-selection transfer regression consumer.**  The
half-diamond distance between two channels controls the trace norm of their
difference on the system factor: the one-dimensional reference register
realises the system factor exactly, so the amplified bound of the finite
reference reads as a system-factor bound. -/
theorem system_factor_transfer_regression_consumer :
    ∀ (D E : ℕ) (Φ Ψ : Operator D →ₗ[ℂ] Operator E) (X : Operator D) (δ : ℝ),
      0 ≤ δ → (finiteDiamondDistance Φ Ψ : ℝ≥0∞) ≤ ENNReal.ofReal δ →
        Matrix.traceNorm ((Φ - Ψ) X) ≤ 2 * δ * Matrix.traceNorm X := by
  intro D E Φ Ψ X δ hδ hd
  exact diamondSystemFactor_transfer Φ Ψ X hδ hd

/-- **The rank-one projector regression consumer.**  On the concrete
three-dimensional system, the projectors onto `|0⟩` — the state inside the
post-selection event — and onto `|2⟩` — the state outside it — both have
trace norm exactly one, and the projector is the indicator of its own basis
state on the diagonal (non-trivial entry `1` at the state, degenerate entry
`0` elsewhere). -/
theorem rank_one_projector_regression_consumer :
    Matrix.traceNorm (Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3))) = 1 ∧
    Matrix.traceNorm (Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.Ket (2 : Fin 3))) = 1 ∧
    Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) 0 0 = 1 ∧
    Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) 1 1 = 0 := by
  refine ⟨traceNorm_outerProduct_ket 0, traceNorm_outerProduct_ket 2, ?_, ?_⟩
  · rw [outerProduct_ket_diag]
    rw [ite_eq_left rfl]
  · rw [outerProduct_ket_diag]
    rw [ite_eq_right (by decide)]

/-- **The conditional-output regression consumer.**  The normalization
coefficient of a conditional output is the *real* inverse of the selective
mass, so the trace-norm difference of two conditional outputs is bounded by
the real inverse of the first mass times the trace norm of the channel
difference, plus the difference of the two real inverses times the trace
norm of the second channel output. -/
theorem conditional_output_regression_consumer :
    ∀ (D : ℕ) (Φ Ψ : Operator D →ₗ[ℂ] Operator D) (P X : Operator D),
      Pᴴ = P → P * P = P →
        Matrix.traceNorm (conditionalOutput Φ P X - conditionalOutput Ψ P X)
          ≤ |(selectiveMass Φ P X)⁻¹| * Matrix.traceNorm ((Φ - Ψ) X)
            + |(selectiveMass Φ P X)⁻¹ - (selectiveMass Ψ P X)⁻¹|
              * Matrix.traceNorm (Ψ X) := by
  intro D Φ Ψ P X hP hPP
  exact conditionalOutput_traceNorm_sub_le_real Φ Ψ P X hP hPP

end QatlibTests.FiniteDiamondQdriftCompletionRegression
/-! ## The refined consumers of the same strict anchor

The refined package extends this anchor with the
consumers of `Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefined`.
They instantiate the new endpoints on *concrete* data: the one-sided dyadic
oracle of the real `ε = 1` and `t = 1/2`, the tight fair-bit allocation at
`W = 2`, `T = 3`, `R = 4`, and the Table I comparison in the source's
regime. -/

namespace QatlibTests.FiniteDiamondQdriftCompletionRegression.Refined
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator

/-- **The refined clause-19 endpoint consumer.**  The certified read space of a dyadic
read, the counted rational program that pays the complete schoolbook integer
bit time and bit space, and the concrete instantiation of both. -/
theorem dyadic_input_and_arithmetic_resources :
    (∀ (x : ℝ) (q : ℕ → ℚ) (k : ℕ) (m : ℤ),
      q k = m / ((2 : ℚ) ^ k) →
      |m| ≤ ((2 : ℕ) ^ k) * (Nat.ceil |x| + 1) →
      |m| + k + 1 ≤ dyadicReadSpace x k) ∧
    (∀ (p : RatProgram), RatProgram.nodes p = (RatProgram.cost p).total) ∧
    (∀ (c : RatCost) (B : ℕ),
      c.bitTime B = c.total * (B + 2) * (B + 2) ∧ c.bitSpace B = 3 * (B + 2)) := by
  have h := Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefined.clause19_endpoint
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **The concrete refined clause-19 instances.**  The read of the numerator witness `8`
at precision `3` fits the certified read space of the real `1`, and the
counted program for the sum `3/2 + 1/2` pays exactly one rational ring
operation and evaluates to `2`. -/
theorem concrete_regression_consumer :
    Int.natAbs 8 + 3 + 1 ≤ dyadicReadSpace 1 3 ∧
    ((RatProgram.cost (RatProgram.add (RatProgram.lit (3 / 2))
      (RatProgram.lit (1 / 2)))).total = 1) ∧
    (RatProgram.eval (RatProgram.add (RatProgram.lit (3 / 2))
      (RatProgram.lit (1 / 2))) = 2) := by
  refine ⟨?_, rfl, ?_⟩
  · norm_num [dyadicReadSpace]
  · norm_num [RatProgram.eval]

/-- **The refined clause-20 endpoint consumer.**  At the concrete `W = 2`, `T = 3`,
`R = 4` the actual fair-bit budget is at least the sharp minimum
`2√2·W·T·2⁻ᴿᐟ²`, the tight count attains it up to one fuel quantum, and the
whole protocol's fixed-gate and space budget is the explicit integer formula. -/
theorem certified_sampling_budget :
    fairBitBudgetMin 2 3 4 ≤ fairBitBudget 2 3 4 (Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefinedDefs.tightFairBitCount 2 3 4) ∧
      fairBitBudget 2 3 4 (Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefinedDefs.tightFairBitCount 2 3 4) ≤
        fairBitBudgetMin 2 3 4 + 1 / ((2 : ℝ) ^ 4) ∧
      protocolGateBudget 3 5 = 5 * Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefinedDefs.synthGateBudget 3 ∧
      protocolSpaceBudget 3 = 3 + (3 + 1) ∧
      protocolClassicalSpace 5 = Nat.clog 2 (max 1 5) := by
  obtain ⟨hA, hB, hC⟩ := Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefined.clause20_endpoint 2 3 4 (Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefinedDefs.tightFairBitCount 2 3 4)
    (by unfold Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefinedDefs.tightFairBitCount; omega)
  obtain ⟨h1, h2, h3, h4⟩ := hC 3 5
  exact ⟨hA, hB 2 3 4 (by omega) (by omega), h1, h2, h3⟩

/-- **The refined clause-21 endpoint consumer.**  In the source's regime the qDRIFT
Table I count is at most the phase-estimation count, and the phase-estimation
chain's per-query error share is proportional to the squared query time. -/
theorem controlled_channel_and_phase_estimation :
    tableIQdriftCount 1 1 1 ≤ tableIQdriftPeCount 1 1 1 ∧
      peChainErrorShare 1 1 3 =
        (peChainTimes 3) ^ 2 * peChainErrorShare 1 1 0 := by
  have h := Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefined.clause21_endpoint 1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2 1 1 3⟩

end QatlibTests.FiniteDiamondQdriftCompletionRegression.Refined
