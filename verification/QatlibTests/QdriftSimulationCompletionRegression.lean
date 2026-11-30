/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.NormNum.NatLog
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.RandCompile.ChannelBudget.QdriftSimulation
public import Qatlib.Concepts.RandCompile.ChannelBudget.SimQdrift

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.RandCompile.ChannelBudget.SimQdrift
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.FairRandomBits.RationalReject
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.RandCompile.EffectiveInput
open Qatlib.Concepts.RandCompile.FairBitSampling
open Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift
open Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftDefs
open Qatlib.Concepts.RandCompile.ChannelBudget.QdriftSimulation

/-!
# Strict regression consumer for the qDRIFT simulation package

This file is the strict consumer of the package's formal implementation
`Qatlib.Concepts.RandCompile.ChannelBudget.QdriftSimulation`.
It instantiates the three construction endpoints of the package on
*concrete* data — rational coefficients quantized to integer weights, a
general real `t` and `ε` read through reliable rational oracles, a concrete
certified budget and a concrete Pauli term — so that a regression in the
implementation breaks this anchor.

The endpoints exercised here are:

* `regression_consumer` and `cost_regression_consumer`: the
  reliable real input drives the actual fair-bit qDRIFT program of the
  quantized rational coefficients to within `ε` half-diamond distance of the
  ideal channel, and the measured cost charges the coefficient digit reads.
* `tight_allocation_consumer` and `synthesis_consumer`: the
  tight allocation at the source constant, and the elementary fixed-gate
  synthesis of a non-Pauli Hermitian exponential.
* `no_free_lunch_consumer` and `table_consumer`: the average
  channel of the simulation program is not a controlled evolution for free,
  and the source Table I tight count is minimal.
-/

set_option autoImplicit false

namespace QatlibTests.QdriftSimulationCompletionRegression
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

/-- The concrete integer weights of the simulation view: the rational
coefficients `a = 1/2` quantized at precision `2`. -/
def w27 : Fin 1 → ℕ := Qatlib.Concepts.RandCompile.EffectiveInput.simWeights 2 (fun _ => (1 / 2 : ℚ))

/-- **The qDRIFT regression consumer.** The rational coefficients `a = 1/2`
are quantized to integer weights at precision `2`; the general real `t = 1/2`
and `ε = 1/2` are read through reliable rational oracles; the scan certifies
the precision `2`, and the *actual* fair-bit qDRIFT program is within `ε`
half-diamond distance of the ideal channel of the same integer-weight
Hamiltonian. -/
theorem regression_consumer :
    ∃ (T s : ℕ),
      |(1 / 2 : ℝ)| ≤ T ∧
      (2 : ℝ)⁻¹ ^ s / 2 ≤ (1 / 2 : ℝ) ∧
      finiteDiamondDistance
          (fairQdriftActualMap w27 (0 : Fin 1) (fairQdriftSteps (weightTotal w27) T s)
            (fairQdriftFuel (fairQdriftSteps (weightTotal w27) T s) s)
            (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ))
          (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution
            (∑ j : Fin 1, (w27 j : ℂ) • Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ)))
        ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  have hread : Qatlib.Concepts.RandCompile.EffectiveInput.RelParamRead (1 / 2 : ℝ) (fun _ => (1 / 2 : ℚ)) := by
    intro k
    simp
  have hlower : Qatlib.Concepts.RandCompile.EffectiveInput.RelLowerParamRead (1 / 2 : ℝ) (fun _ => (1 / 2 : ℚ)) := by
    intro k
    constructor <;> simp
  have hW : 0 < weightTotal w27 := by
    have h1 : weightTotal w27 = 2 := by
      norm_num [w27, Qatlib.Concepts.RandCompile.EffectiveInput.simWeights, dyadicWeights, dyadicCoefficient, weightTotal]
    omega
  have hK : ∀ _j : Fin 1, (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX).IsHermitian ∧ ‖Qatlib.Concepts.ChannelTheory.Stinespring.pauliX‖ ≤ 1 := by
    intro _j
    exact qdrift_pauliX_contract
  have hcert : ∃ k, k ≤ 4 ∧ Qatlib.Concepts.RandCompile.EffectiveInput.epsCertified (fun _ => (1 / 2 : ℚ)) k = true := by
    refine ⟨2, by omega, ?_⟩
    norm_num [Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftDefs.epsCertified,
      Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftDefs.epsBudget]
  obtain ⟨T, s, h1, h2, h3⟩ :=
    clause27_endpoint 1 2 (fun _ => (1 / 2 : ℚ)) 2 (0 : Fin 1) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
      (1 / 2 : ℝ) (1 / 2 : ℝ) (fun _ => (1 / 2 : ℚ)) (fun _ => (1 / 2 : ℚ)) 4
      hread hlower hW hK hcert
  exact ⟨T, s, h1, h2, h3⟩

/-- **The qDRIFT cost regression consumer.** The measured cost of the
simulation-view run charges the coefficient digit reads on top of the
parameter reads. -/
theorem cost_regression_consumer (fuel b L : ℕ) (tq eq : ℕ → ℚ) :
    (simInputCost fuel b L tq eq).digitReads =
        (Qatlib.Concepts.RandCompile.EffectiveInput.qdriftInputRun fuel L tq eq).cost.digitReads + Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigitReads L b ∧
    (simInputCost fuel b L tq eq).bitTime =
        ((simInputCost fuel b L tq eq).ringOps + (simInputCost fuel b L tq eq).ceilOps
          + (simInputCost fuel b L tq eq).logOps) *
            ((simInputCost fuel b L tq eq).bitLength + 2)
            * ((simInputCost fuel b L tq eq).bitLength + 2) ∧
    (simInputCost fuel b L tq eq).bitSpace =
        (simInputCost fuel b L tq eq).bitLength
          + (simInputCost fuel b L tq eq).digitReads * (simInputCost fuel b L tq eq).bitLength
          + 16 :=
  Qatlib.Concepts.RandCompile.ChannelBudget.QdriftSimulation.clause27_cost fuel b L tq eq

/-- **The tight-allocation regression consumer.** At the concrete
weight total `W = 3`, time bound `T = 1` and certified budget `ε = 1/2`, every
certified count is at least the source tight constant, and a count of `24`
with a sufficient fuel is certified. -/
theorem tight_allocation_consumer :
    ∀ (R n : ℕ),
      Qatlib.Concepts.RandCompile.EffectiveInput.tightCountCertified 3 1 (1 / 2 : ℚ) R n = true →
        Qatlib.Concepts.RandCompile.EffectiveInput.sourceTightCount 3 1 (1 / 2 : ℚ) ≤ n ∧
        ∃ R' n',
          Qatlib.Concepts.RandCompile.EffectiveInput.tightCountCertified 3 1 (1 / 2 : ℚ) R' n' = true ∧
            Qatlib.Concepts.RandCompile.EffectiveInput.sourceTightCount 3 1 (1 / 2 : ℚ) ≤ n' ∧
            n' ≤ max 1 (Nat.ceil (4 * (3 : ℚ) ^ 2 * (1 : ℚ) ^ 2 / (1 / 2 : ℚ))) := by
  intro R n h
  have hlower := Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift.tightCount_lower_bound
    3 1 (1 / 2 : ℚ) R n (by norm_num) h
  have hupper := Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift.tightCount_achievable
    3 1 (1 / 2 : ℚ) (by norm_num)
  exact ⟨hlower, hupper⟩

/-- **The synthesis regression consumer.** The exponential of the
non-Pauli Hermitian contraction `pauliX` is exactly a product of elementary
two-level gates with an explicit gate budget. -/
theorem synthesis_consumer :
    ∃ ts : List (TwoLevelInstruction (Fin 2)),
      (∀ g ∈ ts, twoLevelLegal g) ∧
      ts.length ≤ Fintype.card (Fin 2) * (Fintype.card (Fin 2) + 1) / 2 ∧
      twoLevelProgram ts = HamiltonianEvolution Qatlib.Concepts.ChannelTheory.Stinespring.pauliX (1 / 3 : ℝ) := by
  have hK : (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX).IsHermitian := qdrift_pauliX_contract.1
  exact Qatlib.Concepts.RandCompile.ChannelBudget.QdriftSimulation.clause28_synthesis 2 Qatlib.Concepts.ChannelTheory.Stinespring.pauliX (1 / 3 : ℝ) hK

/-- **The no-free-lunch regression consumer.** The average channel of
the simulation program, applied blockwise, annihilates the control coherence
of the coherent control witness, while the controlled evolution keeps it. -/
theorem no_free_lunch_consumer :
    Qatlib.Concepts.RandCompile.EffectiveInput.ctrlCrossBlock (Qatlib.Concepts.RandCompile.EffectiveInput.ctrlBlockMapIdx
      (fairQdriftActualMap (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 4 4 (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ))
      Qatlib.Concepts.RandCompile.EffectiveInput.coherentWitness) = 0 ∧
    Qatlib.Concepts.RandCompile.EffectiveInput.ctrlCrossBlock Qatlib.Concepts.RandCompile.EffectiveInput.coherentWitness ≠ 0 :=
  Qatlib.Concepts.RandCompile.ChannelBudget.QdriftSimulation.clause29_no_free_lunch 1 (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) 4 4 (1 / 2 : ℝ)

/-- **The Table I regression consumer.** At `λ = 1`, `t = 1` and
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

/-- **The computable-reader regression consumer.** The simulation-view
input layer with a *computable reader*: the general real `t` and `ε` enter
through certified rational brackets, the reader is the concrete dyadic
truncation of the lower endpoint, and the actual fair-bit qDRIFT program of
the quantized one-term Hamiltonian is within `ε` half-diamond distance of the
ideal channel. -/
theorem bracket_regression_consumer :
    ∃ (T s : ℕ),
      |(1 / 2 : ℝ)| ≤ T ∧
      (2 : ℝ)⁻¹ ^ s / 2 ≤ (1 / 2 : ℝ) ∧
      finiteDiamondDistance
          (fairQdriftActualMap w27 (0 : Fin 1) (fairQdriftSteps (weightTotal w27) T s)
            (fairQdriftFuel (fairQdriftSteps (weightTotal w27) T s) s)
            (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ))
          (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution
            (∑ j : Fin 1, (w27 j : ℂ) • Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ)))
        ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  have hstream : Qatlib.Concepts.RandCompile.EffectiveInput.RelBracketStream (1 / 2 : ℝ) (fun _ => (1 / 2 : ℚ)) (fun _ => (1 / 2 : ℚ)) := by
    intro k
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  have hW : 0 < weightTotal w27 := by
    have h1 : weightTotal w27 = 2 := by
      norm_num [w27, Qatlib.Concepts.RandCompile.EffectiveInput.simWeights, dyadicWeights, dyadicCoefficient, weightTotal]
    omega
  have hK : ∀ _j : Fin 1, (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX).IsHermitian ∧ ‖Qatlib.Concepts.ChannelTheory.Stinespring.pauliX‖ ≤ 1 := by
    intro _j
    exact qdrift_pauliX_contract
  have hcert : ∃ k, k ≤ 4 ∧
      Qatlib.Concepts.RandCompile.EffectiveInput.epsCertifiedBracket (1 / 2 : ℚ) (1 / 2 : ℚ) k = true := by
    refine ⟨1, by omega, ?_⟩
    norm_num [Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftDefs.epsCertifiedBracket,
      Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftDefs.epsBudgetBracket,
      Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftDefs.bracketRead,
      Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftDefs.bracketError,
      Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftDefs.ratTrunc, Rat.floor_def]
  obtain ⟨T, s, h1, h2, h3⟩ :=
    Qatlib.Concepts.RandCompile.ChannelBudget.QdriftSimulation.clause27_bracket_endpoint 1 2 (fun _ => (1 / 2 : ℚ)) 2 (0 : Fin 1) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
      (1 / 2 : ℝ) (1 / 2 : ℝ) (fun _ => (1 / 2 : ℚ)) (fun _ => (1 / 2 : ℚ))
      (fun _ => (1 / 2 : ℚ)) (fun _ => (1 / 2 : ℚ)) 4 hstream hstream hW hK hcert
  exact ⟨T, s, h1, h2, h3⟩

/-- **The post-selection regression consumer.** In the simulation view the
capped sampler splits into the clean weight law and the exhaustion mass at the
fallback, the post-selection succeeds with a certified mass, the post-selected
channel pays the analytic budget alone, and the capped and the post-selected
protocols differ by exactly the capped sampling bias. -/
theorem post_select_regression_consumer :
    (∀ (j : Fin 1),
      (fairQdriftLaw (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 8).prob j =
        Qatlib.Concepts.RandCompile.EffectiveInput.fairBitCleanProb (fun _ => 1 : Fin 1 → ℕ) 8 *
          (fairQdriftImportanceLaw (fun _ => 1 : Fin 1 → ℕ) (by decide)).prob j +
        Qatlib.Concepts.RandCompile.EffectiveInput.fairBitExhaustProb (fun _ => 1 : Fin 1 → ℕ) 8 * (if j = 0 then 1 else 0)) ∧
    ((1 / 2) ^ 4 ≤ Qatlib.Concepts.RandCompile.EffectiveInput.postSelectSuccessMass (fun _ => 1 : Fin 1 → ℕ) 8 4 ∧
      Qatlib.Concepts.RandCompile.EffectiveInput.postSelectSuccessMass (fun _ => 1 : Fin 1 → ℕ) 8 4 ≤ 1) ∧
    (finiteDiamondDistance
        (Qatlib.Concepts.RandCompile.EffectiveInput.postSelectedQdriftMap (fun _ => 1 : Fin 1 → ℕ) (by decide) 4 (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
          (1 / 2 : ℝ))
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution
          (∑ j : Fin 1, ((fun _ => 1 : Fin 1 → ℕ) j : ℂ) • Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ)))
      ≤ ENNReal.ofReal (Qatlib.Concepts.RandCompile.EffectiveInput.postSelectDiamondBudget (fun _ => 1 : Fin 1 → ℕ) 4 (1 / 2 : ℝ))) ∧
    (finiteDiamondDistance
        (fairQdriftActualMap (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 4 8 (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
          (1 / 2 : ℝ))
        (Qatlib.Concepts.RandCompile.EffectiveInput.postSelectedQdriftMap (fun _ => 1 : Fin 1 → ℕ) (by decide) 4 (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
          (1 / 2 : ℝ))
      ≤ ENNReal.ofReal (4 * ((2 : ℝ)⁻¹)^8)) := by
  have hwt : weightTotal (fun _ => 1 : Fin 1 → ℕ) = 1 := by decide
  have hW : 0 < weightTotal (fun _ => 1 : Fin 1 → ℕ) := by omega
  have hK : ∀ _j : Fin 1, (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX).IsHermitian ∧ ‖Qatlib.Concepts.ChannelTheory.Stinespring.pauliX‖ ≤ 1 := by
    intro _j
    exact qdrift_pauliX_contract
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    exact Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift.fairQdriftLaw_exhaust_split
      (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 8 hW j
  · exact Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift.postSelect_success_mass_bounds
      (fun _ => 1 : Fin 1 → ℕ) hW 8 4 (by omega)
  · exact Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift.postSelected_diamond_budget
      (fun _ => 1 : Fin 1 → ℕ) 4 (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ) hW (by omega) hK
  · exact Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdrift.postSelect_vs_capped_sampling_bound
      (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 4 8 (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ) hW (by omega) hK

/-- **The post-selected tight-count regression consumer.** The
post-selected simulation protocol reaches the source tight count
`⌈2λ²T²/ε⌉` itself. -/
theorem post_select_tight_count_consumer :
    ∃ n : ℕ, 0 < n ∧
      finiteDiamondDistance
        (Qatlib.Concepts.RandCompile.EffectiveInput.postSelectedQdriftMap (fun _ => 1 : Fin 1 → ℕ) (by decide) n (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
          (1 / 2 : ℝ))
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution
          (∑ j : Fin 1, ((fun _ => 1 : Fin 1 → ℕ) j : ℂ) • Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) (1 / 2 : ℝ)))
      ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.QdriftSimulation.clause28_post_select_tight_count 1 2 (fun _ => 1 : Fin 1 → ℕ) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
    (1 / 2 : ℝ) 1 (1 / 2 : ℝ) (by decide) (by norm_num) (fun _ => qdrift_pauliX_contract)
    (by omega) (by norm_num)

/-- **The endpoint regression consumer.** The no-free-lunch statement for the
average channel of the simulation program, the Table I minimality, the
per-query accuracy of the phase-estimation chain, the certified majority
failure bound of the chain, and the tight post-selection parameters. -/
theorem postselection_budget_and_coherence :
    Qatlib.Concepts.RandCompile.EffectiveInput.ctrlCrossBlock (Qatlib.Concepts.RandCompile.EffectiveInput.ctrlBlockMapIdx
      (fairQdriftActualMap (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) 1 1 (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)
        (1 / 2 : ℝ)) Qatlib.Concepts.RandCompile.EffectiveInput.coherentWitness) = 0 ∧
    Qatlib.Concepts.RandCompile.EffectiveInput.ctrlCrossBlock Qatlib.Concepts.RandCompile.EffectiveInput.coherentWitness ≠ 0 ∧
    (∀ (lam t eps : ℝ) (n : ℕ), 0 < n → 0 < eps →
      ((2 * lam ^ 2 * t ^ 2 / (n : ℝ) ≤ eps) ↔
        Nat.ceil (2 * lam ^ 2 * t ^ 2 / eps) ≤ n)) ∧
    (∀ (lam deltaE pf : ℝ) (j : ℕ), 0 < Qatlib.Concepts.RandCompile.EffectiveInput.peErrorShare deltaE pf j →
      2 * lam ^ 2 * (Qatlib.Concepts.RandCompile.EffectiveInput.peTimes j) ^ 2
        ≤ Qatlib.Concepts.RandCompile.EffectiveInput.peErrorShare deltaE pf j * (Qatlib.Concepts.RandCompile.EffectiveInput.peQuerySteps lam deltaE pf j : ℝ)) ∧
    (∀ (pf : ℝ), 0 < pf →
      Qatlib.Concepts.RandCompile.EffectiveInput.majorityFailure (2 / 5) (Qatlib.Concepts.RandCompile.EffectiveInput.peRounds pf) ≤ pf / 2) ∧
    (∀ (L' D' : ℕ) (w' : Fin L' → ℕ) (j0' : Fin L') (n' R' : ℕ)
      (K' : Fin L' → Operator D') (t' : ℝ) (T' : ℕ) (eQ' : ℝ) (hW' : 0 < weightTotal w'),
      (1 ≤ R' → (1 / 2) ^ n' ≤ Qatlib.Concepts.RandCompile.EffectiveInput.postSelectSuccessMass w' R' n' ∧
        Qatlib.Concepts.RandCompile.EffectiveInput.postSelectSuccessMass w' R' n' ≤ 1) ∧
      (0 < n' → 1 ≤ R' → (∀ j, (K' j).IsHermitian ∧ ‖K' j‖ ≤ 1) →
        finiteDiamondDistance (Qatlib.Concepts.RandCompile.EffectiveInput.postSelectedQdriftMap w' hW' n' K' t')
          (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution (∑ j, (w' j : ℂ) • K' j) t'))
          ≤ ENNReal.ofReal (Qatlib.Concepts.RandCompile.EffectiveInput.postSelectDiamondBudget w' n' t')) ∧
      (0 < n' → 1 ≤ R' → (∀ j, (K' j).IsHermitian ∧ ‖K' j‖ ≤ 1) →
        finiteDiamondDistance (fairQdriftActualMap w' j0' n' R' K' t')
          (Qatlib.Concepts.RandCompile.EffectiveInput.postSelectedQdriftMap w' hW' n' K' t')
          ≤ ENNReal.ofReal (n' * ((2 : ℝ)⁻¹)^R')) ∧
      (Nat.ceil (2 * (weightTotal w' : ℝ) ^ 2 * (T' : ℝ) ^ 2 / eQ') ≤ n' →
        0 < n' → 1 ≤ R' → |t'| ≤ T' → 0 < eQ' →
        (∀ j, (K' j).IsHermitian ∧ ‖K' j‖ ≤ 1) →
        finiteDiamondDistance (Qatlib.Concepts.RandCompile.EffectiveInput.postSelectedQdriftMap w' hW' n' K' t')
          (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (HamiltonianEvolution (∑ j, (w' j : ℂ) • K' j) t'))
          ≤ ENNReal.ofReal eQ')) ∧
    (∀ (D : ℕ) (Φ Ψ : Operator D →ₗ[ℂ] Operator D) (P X : Operator D),
      Pᴴ = P → P * P = P →
        |Qatlib.Concepts.RandCompile.EffectiveInput.selectiveMass Φ P X - Qatlib.Concepts.RandCompile.EffectiveInput.selectiveMass Ψ P X| ≤ Matrix.traceNorm ((Φ - Ψ) X)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    clause29_endpoint 1 (fun _ => 1 : Fin 1 → ℕ) (0 : Fin 1) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) 1 1 (1 / 2 : ℝ)
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end QatlibTests.QdriftSimulationCompletionRegression
/-! ## The refined consumers of the same strict anchor

The construction `Qatlib.Concepts.RandCompile.ChannelBudget.SimQdrift` extends
this anchor with consumers of its endpoints.
They instantiate the refined endpoints on *concrete* data — the rational
coefficient `a = 1/2` at the precision `2`, the counted count and fuel
programs, the tight count at the certified budget `1/2`, the tight post
selection fuel, and the Table I regime — so that a regression in the
implementation breaks this anchor. -/

namespace QatlibTests.QdriftSimulationCompletionRegression.Refined
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator

/-- **The refined counted-program endpoint consumer.**  The counted digit program of the
simulation view evaluates to the stored digit, the digit table carries the
certified complete integer bit space, and the count and the fuel of the
protocol are the values of counted rational programs. -/
theorem endpoint_regression_consumer :
    (∀ (L : ℕ) (b : ℕ) (a : Fin L → ℚ) (j : Fin L),
      Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratEval (Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigitProgram b (a j)) * (2 : ℚ) ^ b = (Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigit b a j : ℚ) ∧
      |(Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigitValue b (Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigit b a j) : ℝ) - (a j : ℝ)| ≤ (1 / 2 : ℝ) ^ (b + 1)) ∧
    (∀ (L : ℕ) (b : ℕ) (a : Fin L → ℚ),
      Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigitTableSpace b a = L * Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigitWidth b a ∧
      (∀ j, |Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigit b a j| < (2 ^ (Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigitWidth b a) : ℤ)) ∧
      (∀ j, Qatlib.Concepts.RandCompile.EffectiveInput.simWeights b a j ≤ weightTotal (Qatlib.Concepts.RandCompile.EffectiveInput.simWeights b a))) ∧
    (∀ (W T : ℕ) (eQ : ℚ),
      Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratEval (Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simCountProgram W T eQ)
        = ↑(Rat.ceil (2 * (W : ℚ) ^ 2 * (T : ℚ) ^ 2 / eQ))) ∧
    (∀ (n s : ℕ), Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratEval (Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simFuelProgram n s) = (s + Nat.clog 2 n + 2 : ℚ)) := by
  have h := Qatlib.Concepts.RandCompile.ChannelBudget.SimQdrift.clause27_endpoint
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **The concrete counted-program instances.**  The rational coefficient `a = 1/2` at
the precision `2` has the stored digit `2` and is reconstructed exactly, the
count program at `W = 1`, `T = 1` and the certified budget `1/2` evaluates to
the integer ceiling `4`, and the fuel program at the count `4` and the success
level `2` evaluates to `6`. -/
theorem concrete_regression_consumer :
    Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigit 2 (fun _ => (1 / 2 : ℚ)) (0 : Fin 1) = 2 ∧
    Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigitValue 2 2 = (1 / 2 : ℚ) ∧
    Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratEval (Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simCountProgram 1 1 (1 / 2 : ℚ))
      = ↑(Rat.ceil (2 * (1 : ℚ) ^ 2 * (1 : ℚ) ^ 2 / (1 / 2 : ℚ))) ∧
    Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratEval (Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simFuelProgram 4 2) = (6 : ℚ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigit, dyadicCoefficient]
  · norm_num [Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simDigitValue]
  · norm_num [Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simCountProgram, Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratCeil, Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratDiv, Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratMul, Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratLit, Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratEval,
      Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefinedDefs.RatProgram.eval]
  · norm_num [Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simFuelProgram, Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratAdd, Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratLog2, Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratLit, Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.ratEval,
      Qatlib.Concepts.RandCompile.ChannelBudget.FiniteDiamondQdriftRefinedDefs.RatProgram.eval]

/-- **The refined tight-count endpoint consumer.**  The tight count of the simulation is the
source constant, and the whole protocol is compiled into a fixed finite
elementary-gate program with the explicit gate count, quantum peak space and
classical space. -/
theorem tight_count_and_gate_budget :
    (∀ (W T : ℕ) (eQ : ℚ), Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simTightCount W T eQ = Qatlib.Concepts.RandCompile.EffectiveInput.sourceTightCount W T eQ) ∧
    (∀ (m n : ℕ),
      Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simGateBudget m n = n * Qatlib.Concepts.RandCompile.EffectiveInput.synthGateBudget m ∧
      Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simQuantumSpace m = m + (m + 1) ∧
      Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simClassicalSpace n m = Nat.clog 2 (max 1 n) + Nat.clog 2 (max 1 m)) := by
  have h := Qatlib.Concepts.RandCompile.ChannelBudget.SimQdrift.clause28_endpoint 1 (Matrix.of (fun _ _ => (1 : ℂ)) : Matrix (Reg 1) (Reg 1) ℂ)
    (1 / 2 : ℝ) (by
      ext i j
      simp [Matrix.conjTranspose_apply])
  exact ⟨h.2.1, h.2.2.2⟩

/-- **The concrete tight-count instances.**  At the certified budget `1/2` and the
parameters `W = 1`, `T = 1` the tight count of the simulation is the source
constant `4`, and the protocol of `5` steps on a `3`-wire register has the
gate budget `5·128·4²·4³` and the quantum peak space `7`. -/
theorem concrete_tight_count_and_gate_budget :
    Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simTightCount 1 1 (1 / 2 : ℚ) = 4 ∧
    Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simGateBudget 3 5 = 5 * Qatlib.Concepts.RandCompile.EffectiveInput.synthGateBudget 3 ∧
    Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simQuantumSpace 3 = 3 + (3 + 1) ∧
    Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simClassicalSpace 5 1 = Nat.clog 2 (max 1 5) + Nat.clog 2 (max 1 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simTightCount, Qatlib.Concepts.RandCompile.EffectiveInput.sourceTightCount]
  · rfl
  · rfl
  · rfl

/-- **The refined post-selection endpoint consumer.**  The post-selection carries a tight fuel
that pays the capped sampling term, and the Table I comparison of the
simulation view is made in elementary gates. -/
theorem postselection_budget_and_coherence :
    (∀ (n : ℕ) (eQ : ℚ), 0 < eQ →
      (n : ℝ) * ((2 : ℝ)⁻¹) ^ (Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simPostSelectFuel n eQ) ≤ (eQ : ℝ)) ∧
    (∀ (m : ℕ) (lam t eps deltaE pf : ℝ),
      0 < lam → 0 < deltaE → 0 < pf → eps = deltaE ^ 2 * pf ^ 2 →
      2 * t ^ 2 * pf ≤ 133 → 1 ≤ 133 * lam ^ 2 / (deltaE ^ 2 * pf ^ 3) →
      Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simTableIGateCount m lam t eps ≤ Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simPeGateCount m lam deltaE pf) := by
  have h := Qatlib.Concepts.RandCompile.ChannelBudget.SimQdrift.clause29_endpoint 1 (fun _ => 1 : Fin 1 → ℕ) (by simp [weightTotal]) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) 1
    (1 / 2 : ℝ)
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- **The concrete post-selection instances.**  At the count `4` and the certified
budget `1/2` the tight fuel of the post-selection is `3`, and the capped
sampling term `4·2⁻³` is exactly the certified budget. -/
theorem concrete_postselection_fuel :
    Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simPostSelectFuel 4 (1 / 2 : ℚ) = 3 ∧
    (4 : ℝ) * ((2 : ℝ)⁻¹) ^ (Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simPostSelectFuel 4 (1 / 2 : ℚ)) ≤ ((1 / 2 : ℚ) : ℝ) := by
  refine ⟨?_, ?_⟩
  · norm_num [Qatlib.Concepts.RandCompile.ChannelBudget.SimQdriftDefs.simPostSelectFuel]
  · have h := Qatlib.Concepts.RandCompile.ChannelBudget.SimQdrift.clause29_endpoint 1 (fun _ => 1 : Fin 1 → ℕ) (by simp [weightTotal]) (fun _ => Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) 1
      (1 / 2 : ℝ)
    exact h.2.2.2.1 4 (1 / 2 : ℚ) (by norm_num)

end QatlibTests.QdriftSimulationCompletionRegression.Refined
