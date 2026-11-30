/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.BlockEncoding.Basic
public import QatlibTests.GeneralAdversaryCoreRegression
public import Qatlib.Concepts.SignedWeights.Representations.GeneralAdversaryLoss
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.GeneralAdversary

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open QatlibTests.GeneralAdversaryCoreRegression.GeneralAdversaryFixtures
open QatlibTests.GeneralAdversaryCoreRegression
open Qatlib.Concepts.CompressedQuery.CompressOracle Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.Execution.CircuitCompile
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.StoppingCore.BranchCostCore
open Qatlib.Concepts.StoppingCore.InterruptBridge
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ClassicalTape.TapeCompilation
open Qatlib.Concepts.ConversionCore.WitnessCompile
open Qatlib.Concepts.GramQueryCore.FilteredCert
open Qatlib.Concepts.GramQueryCore.GammaDuality
open Qatlib.Concepts.GramQueryCore.LowerBoundTools
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.SignedWeights.Representations
open Qatlib.Concepts.SignedWeights.Representations.LossCompletion

/-! Strict construction consumers now belong to the published library.
This compatibility entry preserves the former development test module and its retained imports.

The construction adds its own strict
consumers here.  They exercise the four delivered endpoints on *concrete*
instances — a real trace-nonincreasing Kraus family with a positive defect, a
concrete general-alphabet filter with infinite and with rational coordinate
costs, a concrete zero-filter general-alphabet instance, and a concrete
instrument program with its truncation — and pin the concrete numbers that come
out.  Import wiring is not mathematical completion evidence; the consumers
below are. -/
set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.GeneralAdversaryRegression

open Matrix
open scoped Classical BigOperators ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator

/-! ## Concrete instance: a genuine trace-nonincreasing family -/

/-- The concrete one-dimensional Kraus coefficient `3 / 5`. -/
private noncomputable def krausScalar : Operator 1 :=
  Matrix.diagonal (fun _ => (((3 : ℝ) / 5 : ℝ) : ℂ))

/-- The concrete one-dimensional loss coefficient `4 / 5`.  Its square is the
defect `16 / 25`, the part of the input the family does not carry. -/
private noncomputable def lossScalar : Operator 1 :=
  Matrix.diagonal (fun _ => (((4 : ℝ) / 5 : ℝ) : ℂ))

/-- **The defect is the complement of the family.**  On the one-dimensional
concrete instance the family carries `9 / 25` of the weight and the defect is
`16 / 25`. -/
private theorem defect_eq_concrete :
    lossScalar ᴴ * lossScalar = (1 : Operator 1) - krausScalar ᴴ * krausScalar := by
  ext i j
  have hi : i = 0 := Fin.ext_iff.mpr (Nat.lt_one_iff.mp i.isLt)
  have hj : j = 0 := Fin.ext_iff.mpr (Nat.lt_one_iff.mp j.isLt)
  subst hi
  subst hj
  simp [krausScalar, lossScalar, Matrix.mul_apply]
  norm_num

/-- **A genuine trace-nonincreasing family.**  The single Kraus operator is the
scalar `3 / 5`; the defect is the square of the loss coefficient `4 / 5`, which
is positive semidefinite because it is a conjugate transpose product.  The
family is *not* trace preserving: it carries `9 / 25` of the weight of the
input, so the completion must add the missing `16 / 25` as a loss branch. -/
private noncomputable def scalarFamily : LossCompletion 1 1 where
  kraus := fun _ => krausScalar
  defect := lossScalar ᴴ * lossScalar
  defect_eq := by
    have h : ∑ i : Fin 1, (krausScalar)ᴴ * (krausScalar) = krausScalar ᴴ * krausScalar := by
      rw [Fin.sum_univ_succ]
      simp
    rw [h, defect_eq_concrete]
  defect_pos := Matrix.posSemidef_conjTranspose_mul_self lossScalar

/-- The concrete value of the genuine mass of the family on the identity input. -/
private theorem c_genuine_value :
    scalarFamily.genuineMass (1 : Operator 1) = (9 : ℝ) / 25 := by
  have h00 : (krausScalar * krausScalar.conjTranspose) 0 0 = (9 : ℂ) / 25 := by
    simp [krausScalar, Matrix.mul_apply]
    norm_num
  have htrace : Matrix.trace (krausScalar * krausScalar.conjTranspose)
      = (9 : ℂ) / 25 := by
    rw [Matrix.trace]
    simp
    exact h00
  rw [LossCompletion.genuineMass]
  simp only [scalarFamily]
  rw [Fin.sum_univ_succ]
  simp
  rw [htrace]
  norm_num

/-! ## The completion is trace preserving and conserves the weight -/

/-- The completed family of a genuine TNI family is a complete Kraus family. -/
private theorem c_complete :
    ∑ o, (scalarFamily.completed o)ᴴ * (scalarFamily.completed o) = 1 :=
  LossCompletion.completed_complete scalarFamily

/-- The completion identity holds on an arbitrary operator: the unknown mixed or
reference input is covered. -/
private theorem c_reference (A : Operator 1) :
    (∑ i, ((scalarFamily.kraus i)ᴴ * (scalarFamily.kraus i)) * A)
      + ((scalarFamily.lossKraus)ᴴ * (scalarFamily.lossKraus)) * A = A :=
  LossCompletion.completed_reference_law scalarFamily A

/-- On the identity input the completed family carries the whole weight. -/
private theorem c_mass :
    scalarFamily.totalMass (1 : Operator 1) = 1 := by
  have h : (Matrix.trace (1 : Operator 1)).re = 1 := by
    rw [Matrix.trace_one]
    simp
  exact (LossCompletion.completed_no_deletion scalarFamily (1 : Operator 1)).trans h

/-- The genuine part and the loss part exhaust the weight. -/
private theorem c_split :
    scalarFamily.genuineMass (1 : Operator 1) + scalarFamily.lossMass (1 : Operator 1) = 1 := by
  have h : (Matrix.trace (1 : Operator 1)).re = 1 := by
    rw [Matrix.trace_one]
    simp
  exact (LossCompletion.completed_genuine_add_loss scalarFamily (1 : Operator 1)).trans h

/-- **The concrete split of the weight.**  The family carries `9 / 25`, so the
loss branch carries the remaining `16 / 25`: the loss is *added*, not taken
away. -/
private theorem c_split_values :
    scalarFamily.lossMass (1 : Operator 1) = (16 : ℝ) / 25 := by
  have hsplit := c_split
  have hgen := c_genuine_value
  linarith

/-- The loss branch carries exactly the defect. -/
private theorem c_loss_defect :
    scalarFamily.lossMass (1 : Operator 1)
      = (Matrix.trace (scalarFamily.defect * (1 : Operator 1))).re :=
  LossCompletion.lossMass_eq_defect_mass scalarFamily (1 : Operator 1)

/-- The loss weight of a positive input is nonnegative. -/
private theorem c_loss_nonneg :
    0 ≤ scalarFamily.lossMass (1 : Operator 1) :=
  LossCompletion.lossMass_nonneg scalarFamily (1 : Operator 1) (Matrix.PosSemidef.one)

/-- **The loss branch is canonical on the concrete instance.**  The loss
Kraus operator of the concrete family is exactly the concrete loss coefficient
`4 / 5`: among the positive semidefinite operators whose product with its
conjugate transpose is the defect, it is the unique one. -/
private theorem c_canonical :
    scalarFamily.lossKraus = lossScalar := by
  have hpsd : lossScalar.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    show (0 : ℂ) ≤ (((4 : ℝ) / 5 : ℝ) : ℂ)
    rw [RCLike.nonneg_iff]
    norm_num
  have hgram : lossScalarᴴ * lossScalar = scalarFamily.defect := rfl
  exact (LossCompletion.lossKraus_unique scalarFamily lossScalar hpsd hgram).symm

/-- **The completed family, read as an instrument, conserves the whole weight.**
This is the program-level reading of the completion. -/
private theorem c_instrument_mass :
    (∑ o, Matrix.trace ((scalarFamily.instrument).branch o (1 : Operator 1)))
      = Matrix.trace (1 : Operator 1) :=
  LossCompletion.instrument_total_mass_eq scalarFamily (1 : Operator 1)

/-! ## Concrete instances: infinite and rational coordinate costs -/

/-- The concrete general-alphabet query filter that reads the input symbol. -/
private def identFilter : Bool → Fin 1 → Bool := fun x _ => x

/-- Every coordinate of the concrete instance is unqueryable. -/
private def infiniteCost : Fin 1 → ℝ≥0∞ := fun _ => ⊤

/-- Every coordinate of the concrete instance has the finite cost `3`. -/
private def finiteCost : Fin 1 → ℝ≥0∞ := fun _ => 3

/-- Every coordinate of the concrete rational instance has the cost `2`. -/
private def rationalCost : Fin 1 → ℚ≥0 := fun _ => 2

/-- **The `toReal` pseudo-zero is eliminated on a concrete instance.**  The pair
`(false, true)` is separated by the only coordinate, whose cost is infinite: the
`ℝ≥0∞`-valued certified cut cost is infinite, while the published real-valued
reading is `0`.  The real reading therefore is not a source value here. -/
private theorem c_pseudo_zero :
    certifiedCutCostE identFilter infiniteCost false true = ⊤ ∧
      certifiedCutCost identFilter infiniteCost false true = 0 :=
  certifiedCutCostE_top_of_all_infinite identFilter infiniteCost false true
    ⟨0, by simp [identFilter]⟩ (fun j _ => rfl)

/-- On the finite instance the certified cut cost is bounded by the coordinate
cost. -/
private theorem c_finite_bound :
    certifiedCutCostE identFilter finiteCost false true ≤ finiteCost 0 :=
  certifiedCutCostE_le_of_separating identFilter finiteCost false true 0 (by simp [identFilter])

/-- The finite instance has a finite certified cost. -/
private theorem c_finite_not_top :
    certifiedCutCostE identFilter finiteCost false true ≠ ⊤ :=
  certifiedCutCostE_ne_top_of_finite_separating identFilter finiteCost false true 0
    (by simp [identFilter]) (by simp [finiteCost])

/-- **The executable check certifies the concrete pair.** -/
private theorem c_executable_check :
    weightedCutCheck identFilter rationalCost false true 0 = true := by
  simp [weightedCutCheck, identFilter, rationalCost]

/-- **The executable witness certifies the concrete pair.** -/
private theorem c_executable_witness :
    executableCutWitness identFilter rationalCost false true [0] = some 0 := by
  simp [executableCutWitness, weightedCutCheck, identFilter, rationalCost]

/-- **The executable cost is attained by a certifying coordinate** and is minimal
among the certifying coordinates. -/
private theorem c_executable_cost :
    (∃ j ∈ ([0] : List (Fin 1)), weightedCutCheck identFilter rationalCost false true j = true ∧
      rationalCost j = 2) ∧
      (∀ j ∈ ([0] : List (Fin 1)), weightedCutCheck identFilter rationalCost false true j = true →
        2 ≤ rationalCost j) := by
  have h := executableCutCost_attained identFilter rationalCost false true [0] 2
    (by simp [executableCutCost, minRationalCost, certifyingCoords, weightedCutCheck,
      identFilter, rationalCost])
  obtain ⟨⟨j, hj, hjcert, hjcost⟩, hmin⟩ := h
  refine ⟨⟨j, hj, hjcert, hjcost⟩, ?_⟩
  intro j hj hjcert'
  exact hmin j hj hjcert'

/-! ## Concrete instance: a general finite alphabet with a zero filter -/

/-- The concrete constant general-alphabet query filter. -/
private def constantFilter : Bool → Fin 1 → Bool := fun _ _ => false

/-- The concrete source state of the general-alphabet conversion instance. -/
private noncomputable def boolIdentity : Matrix Bool Bool ℂ := 1

/-- The concrete target state of the general-alphabet conversion instance. -/
private noncomputable def boolZero : Matrix Bool Bool ℂ := 0

/-- The constant coordinate is a degenerate filter. -/
private theorem c_constant_filter :
    genFilterDelta constantFilter 0 = 0 :=
  genFilterDelta_eq_zero_of_constant constantFilter 0
    ⟨false, fun _ => rfl⟩

/-- The zero-filter instance keeps `⊤`: the cross-filtered distance of a
nonvanishing difference is infinite, not the Real-division reading `x / 0 = 0`. -/
private theorem c_zero_filter_top :
    crossFilteredGamma2 constantFilter boolIdentity = ⊤ :=
  crossFilteredGamma2_top_of_zeroFilter constantFilter boolIdentity
    (fun j => (c_constant_filter).symm)
    ⟨false, false, by simp [boolIdentity]⟩

/-- The primal value of the general-alphabet conversion SDP is bounded by the
dual cross-filtered value. -/
private theorem c_primal_dual :
    stateConversionSDPGeneral constantFilter 0 boolIdentity boolZero
      ≤ crossFilteredGamma2 constantFilter (boolIdentity - boolZero) :=
  stateConversionSDPGeneral_le_crossFilteredGamma2 constantFilter 0 boolIdentity boolZero
    (by simp) (Matrix.PosSemidef.zero)

/-! ## Concrete instance: a program and its truncation -/

/-- The concrete one-dimensional identity oracle. -/
private def identOracle : Operator 1 := 1

/-- The concrete well-formed one-step program: a single query. -/
private def queryProgram : InstrumentCircuit 1 := .step .query (.halt true)

/-- **The common stopping decision.** -/
private theorem c_common_stop :
    commonStop 3 3 = true ∧ commonStop 3 4 = false := by
  simp [commonStop]

/-- **No branch of the truncated execution paid more than the shared budget.** -/
private theorem truncation_query_budget :
    ∀ t ∈ instrumentCircuitMixedTraces identOracle (truncateInstrumentQueries queryProgram 2)
        (1 : Operator 1), t.queries ≤ 2 :=
  truncated_trace_queries_le identOracle queryProgram (1 : Operator 1) 2

/-- **The truncation conserves the whole weight.** -/
private theorem c_total_mass :
    instrumentTotalMass identOracle (truncateInstrumentQueries queryProgram 2) (1 : Operator 1)
      = (Matrix.trace (1 : Operator 1)).re :=
  truncated_total_mass_eq identOracle (Matrix.unitaryGroup (Fin 1) ℂ).one_mem queryProgram
    (by simp only [queryProgram, instrumentCircuitWellFormed]) (1 : Operator 1) 2

/-- **The truncation deletes nothing:** the accepted reports and the never reports
exhaust the whole weight. -/
private theorem c_no_deletion :
    acceptedMass identOracle queryProgram (1 : Operator 1) 2
      + neverMass identOracle queryProgram (1 : Operator 1) 2
      = instrumentTotalMass identOracle (truncateInstrumentQueries queryProgram 2) (1 : Operator 1) :=
  acceptedMass_add_neverMass_eq_total identOracle queryProgram (1 : Operator 1) 2

/-- **The never reports are charged against their own execution.** -/
private theorem c_never_ledger :
    neverQueryCost identOracle queryProgram (1 : Operator 1) 2
      ≤ instrumentCircuitExpectedQueries identOracle
        (truncateInstrumentQueries queryProgram 2) (1 : Operator 1) :=
  neverQueryCost_le_truncated_expected identOracle queryProgram (1 : Operator 1)
    (Matrix.PosSemidef.one) 2

/-- **The never reports are charged at most the shared budget.** -/
private theorem c_never_budget :
    neverQueryCost identOracle queryProgram (1 : Operator 1) 2
      ≤ (2 : ℝ) * neverMass identOracle queryProgram (1 : Operator 1) 2 :=
  neverQueryCost_le_budget_mul_neverMass identOracle queryProgram (1 : Operator 1)
    (Matrix.PosSemidef.one) 2

/-! ## The general-POVM purification stage: concrete consumers -/

section PvmPurification


/-- The two-register outcome label: the second basis state carries the
outcome `true`, the first one carries `false`. -/
private def twoRegisterLabel : Fin 2 → Bool := fun h => h.val == 1

/-- The uniform state of the two-register readout. -/
private noncomputable def twoRegisterState : QState (Fin 2) :=
  fun _ => ((1 : ℝ) / Real.sqrt 2 : ℂ)

/-- **The uniform two-register state is normalized.** -/
private theorem twoRegisterState_normalized : Normalized twoRegisterState := by
  norm_num [Normalized, twoRegisterState, Fin.sum_univ_two]

/-- **The concrete outcome POVM is a POVM.** -/
private theorem twoRegisterLabel_isPovm : IsPovm (labelPovm twoRegisterLabel) :=
  isPovm_labelPovm twoRegisterLabel

/-- **The concrete readout splits its weight between the two outcomes.**  Each
outcome carries exactly half of the uniform weight. -/
private theorem twoRegisterLabel_prob :
    povmProb (labelPovm twoRegisterLabel) true twoRegisterState = 1 / 2 ∧
      povmProb (labelPovm twoRegisterLabel) false twoRegisterState = 1 / 2 := by
  constructor
  · rw [labelPovm_povmProb]
    simp only [MeasureProb, BornProb]
    have hcard : (outcomeEvent twoRegisterLabel true).card = 1 := by
      unfold outcomeEvent
      decide
    have hterm : ∀ x : Fin 2, ‖twoRegisterState x‖ ^ 2 = (1 / 2 : ℝ) := by
      intro x
      norm_num [twoRegisterState]
    simp_rw [hterm]
    rw [Finset.sum_const, hcard]
    norm_num
  · rw [labelPovm_povmProb]
    simp only [MeasureProb, BornProb]
    have hcard : (outcomeEvent twoRegisterLabel false).card = 1 := by
      unfold outcomeEvent
      decide
    have hterm : ∀ x : Fin 2, ‖twoRegisterState x‖ ^ 2 = (1 / 2 : ℝ) := by
      intro x
      norm_num [twoRegisterState]
    simp_rw [hterm]
    rw [Finset.sum_const, hcard]
    norm_num

/-- The uniform weight on the two-point input. -/
private noncomputable def uniformWeight : QState Bool :=
  fun _ => ((1 : ℝ) / Real.sqrt 2 : ℂ)

/-- **The uniform weight is normalized.** -/
private theorem uniformWeight_normalized : Normalized uniformWeight := by
  norm_num [Normalized, uniformWeight, Fintype.sum_bool]

/-- **The general POVM output condition reaches the purified register.**  The
Born probability of the dilated state on the outcome event is the POVM
probability of the original state. -/
private theorem twoRegisterLabel_lift_transport :
    MeasureProb (povmLiftMatrix (labelPovm twoRegisterLabel) *ᵥ twoRegisterState)
        (outcomeEvent Prod.fst true)
      = povmProb (labelPovm twoRegisterLabel) true twoRegisterState :=
  povm_output_condition_transports_to_lift (labelPovm twoRegisterLabel)
    twoRegisterLabel_isPovm twoRegisterState true

/-- **The concrete general-POVM terminal bound.**  The success condition is
stated on the POVM itself — not on a hard label — and the source's
`2√(ε(1−ε)) + 2ε` terminal factor bounds the progress read out on the
purified register, with the operator norm of the witness pinned at `1`. -/
example :
    |advProgress booleanQueryGamma uniformWeight
        (fun _ => (povmLiftMatrix (labelPovm twoRegisterLabel) : Matrix (Bool × Fin 2) (Fin 2) ℂ)
          *ᵥ twoRegisterState)|
      ≤ (2 * Real.sqrt ((1 : ℝ) / 2 * (1 - 1 / 2)) + 2 * ((1 : ℝ) / 2)) * ‖booleanQueryGamma‖ := by
  refine general_povm_final_progress Bool (Fin 2) Bool booleanQueryGamma uniformWeight
    (labelPovm twoRegisterLabel) twoRegisterLabel_isPovm (fun _ => twoRegisterState) id (1 / 2)
    booleanQueryGamma_hermitian uniformWeight_normalized ?_ ?_ (by norm_num) (by norm_num) ?_
  · intro x
    exact twoRegisterState_normalized
  · intro x y hxy
    subst hxy
    simp [booleanQueryGamma]
  · intro x
    rcases twoRegisterLabel_prob with ⟨ht, hf⟩
    have hx : povmProb (labelPovm twoRegisterLabel) (id x) ((fun _ => twoRegisterState) x)
        = 1 / 2 := by
      cases x
      · simp [hf]
      · simp [ht]
    rw [hx]
    norm_num

/-- **The witness operator norm is the concrete number `1`.** -/
private theorem concrete_witness_norm : ‖booleanQueryGamma‖ = 1 := booleanQueryGamma_norm

/-- The concrete one-coordinate general-alphabet input. -/
private def concreteInput : Bool → Fin 1 → Bool := fun x _ => x

/-- The concrete one-coordinate separating function. -/
private def concreteG : Bool → Bool := id

/-- **The concrete cost-vector monotonicity.**  Doubling the cost of the single
coordinate can only raise the source value. -/
example : advAlphaR concreteInput concreteG (fun _ => 1)
    ≤ advAlphaR concreteInput concreteG (fun _ => 2) :=
  advAlphaR_mono_of_cost_le concreteInput concreteG (fun _ => 1) (fun _ => 2)
    (fun _ => by norm_num) (fun _ => by norm_num)

/-- **The real zero division is not the source value.**  The real convention
`x / 0 = 0` is turned into the source's printed `⊤` only by the reciprocal. -/
example : (ENNReal.ofReal (0 : ℝ))⁻¹ = ⊤ := real_zero_reciprocal_is_top


/-! ## Concrete projective-output instance: the original-register `-2ε` endpoint

The delivered construction of the *projective* stage replaces the published
interface's **purified** readout by a readout on the **original** register.
The instance below is the smallest non-trivial one: a two-outcome projective
measurement on a two-level register, and a two-element input whose two states
sit in the two outcome ranges.

-/

/-- **The product of two diagonal matrices** on a two-level register. -/
private theorem diagonal_mul {d e : Fin 2 → ℂ} :
    (Matrix.diagonal d) * (Matrix.diagonal e)
      = Matrix.diagonal (fun i => d i * e i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_apply, Matrix.mul_apply]

/-- **The sum of two diagonal matrices** on a two-level register. -/
private theorem diagonal_add {d e : Fin 2 → ℂ} :
    (Matrix.diagonal d) + (Matrix.diagonal e) = Matrix.diagonal (fun i => d i + e i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply]

/-- **The conjugate transpose of a real diagonal matrix.** -/
private theorem diagonal_conj {d : Fin 2 → ℂ} (hd : ∀ i, (starRingEnd ℂ) (d i) = d i) :
    (Matrix.diagonal d : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = Matrix.diagonal d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, hd]

/-- **A diagonal matrix acts on a vector level by level.** -/
private theorem diagonal_mulVec {d : Fin 2 → ℂ} (v : Fin 2 → ℂ) :
    (Matrix.diagonal d) *ᵥ v = fun i => d i * v i := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, Matrix.diagonal_apply]

/-- The projector onto the first level of the two-level register. -/
private noncomputable def projZero : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then (1 : ℂ) else 0)

/-- The projector onto the second level of the two-level register. -/
private noncomputable def projOne : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = 1 then (1 : ℂ) else 0)

/-- **The diagonal projectors of a two-level register.**  They are idempotent,
self-adjoint, mutually orthogonal, and they sum to the identity — a complete
projective measurement. -/
private noncomputable def concreteProjectors : OrthogonalProjectors (Fin 2) (Fin 2) where
  proj := fun y => if y = 0 then projZero else projOne
  hidem := by
    intro y
    fin_cases y
    · show projZero * projZero = projZero
      simp only [projZero]
      rw [diagonal_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · show projOne * projOne = projOne
      simp only [projOne]
      rw [diagonal_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  hherm := by
    intro y
    fin_cases y
    · show (projZero : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = projZero
      exact diagonal_conj (fun i => by fin_cases i <;> simp)
    · show (projOne : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = projOne
      exact diagonal_conj (fun i => by fin_cases i <;> simp)
  horth := by
    intro y y' hyy'
    fin_cases y <;> fin_cases y'
    · exact absurd rfl hyy'
    · show projZero * projOne = 0
      simp only [projZero, projOne]
      rw [diagonal_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · show projOne * projZero = 0
      simp only [projZero, projOne]
      rw [diagonal_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · exact absurd rfl hyy'
  hsum := by
    have h : (∑ y : Fin 2, (if y = 0 then projZero else projOne)) = projZero + projOne := by
      simp
    rw [h]
    show projZero + projOne = 1
    simp only [projZero, projOne]
    rw [diagonal_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The two computational basis states of the two-level register. -/
private noncomputable def levelState (i : Fin 2) : QState (Fin 2) :=
  fun j => if j = i then (1 : ℂ) else 0

/-- **The two outcomes are measured with probability one on their own level.** -/
private theorem concrete_born_is_one :
    ∀ (i : Fin 2),
      (Qatlib.Foundations.PureStateMath.Inner (levelState i) (concreteProjectors.proj i *ᵥ levelState i)).re = 1 := by
  intro i
  fin_cases i
  · have hmul : concreteProjectors.proj 0 *ᵥ levelState 0 = levelState 0 := by
      show (Matrix.diagonal (fun i => if i = 0 then (1 : ℂ) else 0)) *ᵥ levelState 0
        = levelState 0
      rw [diagonal_mulVec]
      funext j
      fin_cases j <;> simp [levelState]
    show (Qatlib.Foundations.PureStateMath.Inner (levelState 0) (concreteProjectors.proj 0 *ᵥ levelState 0)).re = 1
    rw [hmul, Qatlib.Foundations.PureStateMath.inner_self]
    simp [levelState]
  · have hmul : concreteProjectors.proj 1 *ᵥ levelState 1 = levelState 1 := by
      show (Matrix.diagonal (fun i => if i = 1 then (1 : ℂ) else 0)) *ᵥ levelState 1
        = levelState 1
      rw [diagonal_mulVec]
      funext j
      fin_cases j <;> simp [levelState]
    show (Qatlib.Foundations.PureStateMath.Inner (levelState 1) (concreteProjectors.proj 1 *ᵥ levelState 1)).re = 1
    rw [hmul, Qatlib.Foundations.PureStateMath.inner_self]
    simp [levelState]

/-- **The correct components of the two outcomes are orthogonal.**  This is the
effect-range orthogonality that the published interface does not expose: on the
original register the two correct components live in orthogonal outcome
ranges. -/
private theorem concrete_correct_orthogonal :
    Qatlib.Foundations.PureStateMath.Inner (projectiveCorrect concreteProjectors id levelState 0)
        (projectiveCorrect concreteProjectors id levelState 1) = 0 := by
  have hmul0 : concreteProjectors.proj 0 *ᵥ levelState 0 = levelState 0 := by
    show (Matrix.diagonal (fun i => if i = 0 then (1 : ℂ) else 0)) *ᵥ levelState 0 = levelState 0
    rw [diagonal_mulVec]
    funext j
    fin_cases j <;> simp [levelState]
  have hmul1 : concreteProjectors.proj 1 *ᵥ levelState 1 = levelState 1 := by
    show (Matrix.diagonal (fun i => if i = 1 then (1 : ℂ) else 0)) *ᵥ levelState 1 = levelState 1
    rw [diagonal_mulVec]
    funext j
    fin_cases j <;> simp [levelState]
  show Qatlib.Foundations.PureStateMath.Inner (concreteProjectors.proj 0 *ᵥ levelState 0)
      (concreteProjectors.proj 1 *ᵥ levelState 1) = 0
  rw [hmul0, hmul1]
  simp [levelState, Qatlib.Foundations.PureStateMath.inner_apply]

/-- The concrete adversary matrix of the two-element input: the two inputs are
mapped to two *different* outcomes, so the matrix may be non-zero off the
diagonal and must vanish on it. -/
private def concreteGamma : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- **The correct component's own quadratic form vanishes** on the original
register for the concrete projective measurement. -/
private theorem concrete_self_term_vanishes :
    Qatlib.Foundations.PureStateMath.Inner
        (advStack (fun _ => (1 : ℂ))
          (fun x => projectiveCorrect concreteProjectors id levelState x))
      (TensorGate concreteGamma (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        (advStack (fun _ => (1 : ℂ))
          (fun x => projectiveCorrect concreteProjectors id levelState x)))
      = 0 := by
  have h := projective_correct_component_self_term_vanishes
    concreteGamma (fun _ => (1 : ℂ)) concreteProjectors levelState id
    (fun x y hxy => by
      have hxy' : x = y := by simpa using hxy
      subst hxy'
      fin_cases x <;> simp [concreteGamma])
  exact h


/-- The concrete weight of the two-element input: uniform, with each weight of
magnitude `1 / √2`. -/
private noncomputable def concreteWeight : QState (Fin 2) :=
  fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ)

/-- The concrete weight is normalized. -/
private theorem concreteWeight_normalized : Normalized concreteWeight := by
  unfold Normalized
  simp [concreteWeight, Real.sq_sqrt]

/-- The two level states are normalized. -/
private theorem levelState_normalized (i : Fin 2) : Normalized (levelState i) := by
  unfold Normalized
  fin_cases i <;> simp [levelState]

/-- The concrete adversary matrix is Hermitian. -/
private theorem concreteGamma_hermitian : concreteGamma.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [concreteGamma, Matrix.conjTranspose_apply]

/-- **The terminal bound on the original register, on the concrete projective
instance.**  The two states sit exactly in the two outcome ranges, so the
outcome is read out with probability one and the adversary progress vanishes
on the original register — no purification anywhere. -/
private theorem concrete_original_register_bound :
    |advProgress concreteGamma concreteWeight levelState|
      ≤ (2 * Real.sqrt (0 * (1 - 0)) + 2 * 0) * ‖concreteGamma‖ := by
  have h := projective_final_progress_on_original_register (Fin 2) (Fin 2) (Fin 2)
    concreteGamma concreteWeight concreteProjectors levelState id 0
    concreteGamma_hermitian concreteWeight_normalized levelState_normalized
    (fun x y hxy => by
      have hxy' : x = y := by simpa using hxy
      subst hxy'
      fin_cases x <;> simp [concreteGamma])
    (by norm_num) (by norm_num)
    (fun x => by
      show 1 - 0 ≤ povmProb (projectivePovm concreteProjectors) x (levelState x)
      have hp : povmProb (projectivePovm concreteProjectors) x (levelState x)
          = (Qatlib.Foundations.PureStateMath.Inner (levelState x)
            (concreteProjectors.proj x *ᵥ levelState x)).re := rfl
      rw [hp]
      have hb := concrete_born_is_one x
      linarith)
  exact h

/-! ### The general-alphabet effective witness generation, on concrete data

The instance below has a **general alphabet** — the two-symbol alphabet
`Fin 2`, not `Bool` — one query coordinate, and a cross-output function.  The
witness is *generated* here: the source's two-point cut witness on the
cross-output pair, scaled into a feasible witness of the general-alphabet SDP.
The consumers check the concrete numbers and the concrete certificate. -/
namespace GeneralAlphabetWitness

/-- The concrete general-alphabet instance: the two-symbol alphabet `Fin 2`,
one query coordinate, and the input's own symbol as the query answer. -/
def concreteInput : Fin 2 → Fin 1 → Fin 2 := fun x _ => x

/-- The concrete cross-output function of the instance. -/
def concreteFunction : Fin 2 → Fin 2 := fun x => x

/-- The concrete coordinate costs of the instance. -/
def concreteCost : Fin 1 → ℝ≥0∞ := fun _ => 1

/-- The separating coordinate of the instance. -/
def concreteCoord : Fin 1 := 0

/-- **The coordinate separates the pair.**  The general-alphabet filter at that
coordinate keeps the cut witness. -/
theorem concrete_coordinate_separates :
    concreteInput 0 concreteCoord ≠ concreteInput 1 concreteCoord := by
  simp [concreteInput]

/-- **The filter at the separating coordinate keeps the whole cut witness.** -/
theorem concrete_filter_keeps_witness :
    genAdvFilter concreteInput (cutWitness 0 1) concreteCoord = cutWitness 0 1 :=
  genAdvFilter_cutWitness concreteInput 0 1 concreteCoord (by simp [concreteInput])

/-- **The generated witness is normalized on the concrete instance.** -/
theorem concrete_generated_witness_norm : ‖genCutWitness (X := (Fin 2)) 0 1‖ = 1 :=
  genCutWitness_norm (X := (Fin 2)) 0 1 (by decide)

/-- **The generated witness is feasible for the general-alphabet SDP.**  Its
filter budget is below one at every coordinate of the instance. -/
theorem concrete_generated_witness_filter_le_one :
    ‖genFilterDelta concreteInput concreteCoord ⊙ genCutWitness (X := (Fin 2)) 0 1‖ ≤ 1 :=
  genCutWitness_filter_le_one (X := (Fin 2)) concreteInput 0 1 (by decide) concreteCoord

/-- **The general-alphabet adversary value of the concrete instance is at least
one.**  This is the element-distinctness reading of the source's
general-alphabet adversary: one pair of inputs with different outputs forces an
adversary value of at least one. -/
theorem concrete_adversary_value_ge_one :
    1 ≤ genAdversaryValue concreteInput concreteFunction := by
  refine gen_adversaryValue_ge_one_of_cross_output concreteInput concreteFunction 0 1 ?_
  simp [concreteFunction]

/-- **The certified coordinate value of the concrete instance.**  The cost of
the separating coordinate is at most the source's cost-weighted witness term:
the witness norm dominates the filter norm there, so the ratio is at least
one. -/
theorem concrete_certified_coordinate :
    concreteCost concreteCoord ≤ concreteCost concreteCoord *
        ENNReal.ofReal ‖cutWitness (X := (Fin 2)) 0 1‖ /
          ENNReal.ofReal ‖genAdvFilter concreteInput (cutWitness 0 1) concreteCoord‖ := by
  refine gen_cutWitness_certified_coordinate concreteInput concreteCost 0 1 concreteCoord ?_
  simp [concreteInput]

end GeneralAlphabetWitness

/-! ## Concrete variable-round executions and their query ledgers

The endpoints added by this stage are exercised here on two *concrete*
variable-round executions:

* `neverNext` — a single state that loops on itself and never reports an
  output.  Its truncated ledger is empty at every fuel, its discarded mass is
  the unit mass, and its expected query count is `⊤`: this is the source's
  infinite-execution case, and it shows that truncation is exactly what makes
  a ledger finite.
* `twoStepNext` — two states; the execution takes one transition into the
  second state and reports its output on the next one.  It halts after
  exactly two charged transitions, and the numbers below pin the whole
  truncated/original comparison on it. -/

namespace VariableRoundLedger

/-- The **never-halting execution**: the single state loops on itself. -/
private noncomputable def neverNext : Fin 1 → PMF (Configuration (Fin 1) (Fin 1)) :=
  fun _ => PMF.pure (Sum.inr 0)

/-- The **two-step execution**: the first state advances to the second, and
the second reports the output. -/
private noncomputable def twoStepNext : Fin 2 → PMF (Configuration (Fin 2) (Fin 1)) :=
  fun s => if s = 0 then PMF.pure (Sum.inr 1) else PMF.pure (Sum.inl 0)

/-- **One charged transition extends a run by exactly one query.**  The
helper used by both concrete instances. -/
private theorem runFor_succ {S O : Type} (next : S → PMF (Configuration S O))
    (cfg c d : Configuration S O) (j : ℕ)
    (htick : RandomizedExecution.tick next cfg = PMF.pure (c, 1))
    (hrun : RandomizedExecution.runFor next j c = PMF.pure (d, j)) :
    RandomizedExecution.runFor next (j + 1) cfg = PMF.pure (d, j + 1) := by
  rw [show RandomizedExecution.runFor next (j + 1) cfg
      = CostedLaw.bind (RandomizedExecution.tick next cfg) (RandomizedExecution.runFor next j) from rfl]
  rw [htick]
  show PMF.bind (PMF.pure (c, 1))
      (fun x => CostedLaw.charge x.2 (RandomizedExecution.runFor next j x.1))
      = PMF.pure (d, j + 1)
  rw [PMF.pure_bind, hrun]
  show CostedLaw.charge 1 (PMF.pure (d, j)) = PMF.pure (d, j + 1)
  rw [CostedLaw.charge, PMF.pure_map]
  have h : ((d, j).1, 1 + (d, j).2) = (d, j + 1) := by
    apply Prod.ext
    · rfl
    · show 1 + j = j + 1
      omega
  rw [h]

/-- **The never-halting run is still running after `j` transitions.** -/
private theorem never_runFor (j : ℕ) :
    RandomizedExecution.runFor neverNext j (Sum.inr 0) = PMF.pure (Sum.inr 0, j) := by
  induction j with
  | zero =>
    show CostedLaw.ret (Sum.inr 0) = PMF.pure (Sum.inr 0, 0)
    rfl
  | succ j ih =>
    have htick : RandomizedExecution.tick neverNext (Sum.inr 0) = PMF.pure (Sum.inr 0, 1) := by
      show (PMF.pure (Sum.inr 0)).map (fun cfg => (cfg, 1)) = PMF.pure (Sum.inr 0, 1)
      rw [PMF.pure_map]
    have h := runFor_succ neverNext (Sum.inr 0) (Sum.inr 0) (Sum.inr 0) j htick ih
    simpa only [Nat.succ_eq_add_one] using h

/-- **The pending mass of a run that is still in a running state is the unit
mass**: all of the execution's mass is pending. -/
private theorem pendingMass_of_running {S O : Type} [Fintype S]
    (next : S → PMF (Configuration S O)) (cfg : Configuration S O)
    (fuel : ℕ) (s₀ : S)
    (hrun : RandomizedExecution.runFor next fuel cfg = PMF.pure (Sum.inr s₀, fuel)) :
    pendingMass next cfg fuel = 1 := by
  classical
  simp only [pendingMass, hrun, PMF.pure_apply]
  rw [Finset.sum_eq_single_of_mem (a := s₀) (Finset.mem_univ s₀)
    (fun b _ hb => by
      apply Finset.sum_eq_zero
      intro k hk
      simp [hb])]
  rw [Finset.sum_eq_single_of_mem (a := fuel) (Finset.mem_range.mpr (by omega))
    (fun b _ hb => by simp [hb])]
  norm_num

/-- **The pending mass of a run that has halted is zero.** -/
private theorem pendingMass_of_halted {S O : Type} [Fintype S]
    (next : S → PMF (Configuration S O)) (cfg : Configuration S O)
    (fuel : ℕ) (o : O)
    (hrun : RandomizedExecution.runFor next fuel cfg = PMF.pure (Sum.inl o, fuel)) :
    pendingMass next cfg fuel = 0 := by
  classical
  simp only [pendingMass, hrun, PMF.pure_apply]
  apply Finset.sum_eq_zero
  intro s hs
  apply Finset.sum_eq_zero
  intro k hk
  simp

/-- **The never-halting execution has unit pending mass at every fuel.** -/
private theorem never_pendingMass (fuel : ℕ) :
    pendingMass neverNext (Sum.inr 0) fuel = 1 :=
  pendingMass_of_running neverNext (Sum.inr 0) fuel 0 (never_runFor fuel)

/-- **The never-halting execution has unit nontermination mass.**  Its
infinitely many transitions are the source's `⊤` term. -/
private theorem never_nonterminationMass :
    nonterminationMass neverNext (Sum.inr 0) = 1 := by
  rw [nonterminationMass]
  refine le_antisymm ?_ ?_
  · exact (ciInf_le' (fun fuel => pendingMass neverNext (Sum.inr 0) fuel) 0).trans
      (never_pendingMass 0).le
  · exact le_ciInf fun fuel => (never_pendingMass fuel).symm.le

/-- **The never-halting execution's truncated ledger has no mass at all.** -/
private theorem never_truncated_ledger_zero (fuel : ℕ) (o : Fin 1) (k : ℕ) :
    truncatedQueryLedger neverNext (Sum.inr 0) fuel (o, k) = 0 := by
  simp only [truncatedQueryLedger]
  rw [never_runFor, PMF.pure_apply]
  simp

/-- **The never-halting execution discards the whole mass when truncated.** -/
private theorem never_discardedMass (fuel : ℕ) :
    discardedMass neverNext (Sum.inr 0) fuel = 1 := by
  show pendingMass neverNext (Sum.inr 0) fuel = 1
  exact never_pendingMass fuel

/-- **The never-halting execution has an infinite expected query count.**  The
source refuses an unconditional finite bound for an infinite execution, and
this is the instance that forces it. -/
private theorem never_unboundedQueryCount :
    unboundedQueryCount neverNext (Sum.inr 0) = ⊤ :=
  unboundedQueryCount_eq_top_of_nontermination neverNext (Sum.inr 0) (by
    rw [never_nonterminationMass]
    norm_num)

/-- **The never-halting execution spends exactly one query per fuel when
truncated.**  The truncated expected query count is the fuel itself. -/
private theorem never_truncatedQueryCount (fuel : ℕ) :
    truncatedQueryCount neverNext (Sum.inr 0) fuel = ((fuel : ℕ) : ℝ≥0∞) := by
  show CostedLaw.expectedCost (RandomizedExecution.runFor neverNext fuel (Sum.inr 0))
      = ((fuel : ℕ) : ℝ≥0∞)
  rw [never_runFor]
  simp only [CostedLaw.expectedCost, CostedLaw.expectation_pure]

/-- **The two-step execution reaches the second state after one transition.** -/
private theorem twoStep_runFor_one :
    RandomizedExecution.runFor twoStepNext 1 (Sum.inr 0) = PMF.pure (Sum.inr 1, 1) := by
  have htick : RandomizedExecution.tick twoStepNext (Sum.inr 0) = PMF.pure (Sum.inr 1, 1) := by
    show (twoStepNext 0).map (fun cfg => (cfg, 1)) = PMF.pure (Sum.inr 1, 1)
    have h0 : twoStepNext 0 = PMF.pure (Sum.inr 1) := by simp [twoStepNext]
    rw [h0, PMF.pure_map]
  have hbase : RandomizedExecution.runFor twoStepNext 0 (Sum.inr 1) = PMF.pure (Sum.inr 1, 0) := by
    show CostedLaw.ret (Sum.inr 1) = PMF.pure (Sum.inr 1, 0)
    rfl
  have h := runFor_succ twoStepNext (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) 0 htick hbase
  simpa using h

/-- **The two-step execution halts on the transition out of the second
state.** -/
private theorem twoStep_runFrom_one :
    RandomizedExecution.runFor twoStepNext 1 (Sum.inr 1) = PMF.pure (Sum.inl 0, 1) := by
  have htick : RandomizedExecution.tick twoStepNext (Sum.inr 1) = PMF.pure (Sum.inl 0, 1) := by
    show (twoStepNext 1).map (fun cfg => (cfg, 1)) = PMF.pure (Sum.inl 0, 1)
    have h1 : twoStepNext 1 = PMF.pure (Sum.inl 0) := by simp [twoStepNext]
    rw [h1, PMF.pure_map]
  have hbase : RandomizedExecution.runFor twoStepNext 0 (Sum.inl 0) = PMF.pure (Sum.inl 0, 0) := by
    show CostedLaw.ret (Sum.inl 0) = PMF.pure (Sum.inl 0, 0)
    rfl
  have h := runFor_succ twoStepNext (Sum.inr 1) (Sum.inl 0) (Sum.inl 0) 0 htick hbase
  simpa using h

/-- **The two-step execution halts after exactly two transitions.** -/
private theorem twoStep_runFor_two :
    RandomizedExecution.runFor twoStepNext 2 (Sum.inr 0) = PMF.pure (Sum.inl 0, 2) := by
  have htick : RandomizedExecution.tick twoStepNext (Sum.inr 0) = PMF.pure (Sum.inr 1, 1) := by
    show (twoStepNext 0).map (fun cfg => (cfg, 1)) = PMF.pure (Sum.inr 1, 1)
    have h0 : twoStepNext 0 = PMF.pure (Sum.inr 1) := by simp [twoStepNext]
    rw [h0, PMF.pure_map]
  have h := runFor_succ twoStepNext (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) 1 htick twoStep_runFrom_one
  simpa using h

/-- **The two-step execution is still pending after one transition.** -/
private theorem twoStep_pendingMass_one :
    pendingMass twoStepNext (Sum.inr 0) 1 = 1 :=
  pendingMass_of_running twoStepNext (Sum.inr 0) 1 1 twoStep_runFor_one

/-- **The two-step execution has halted after two transitions.** -/
private theorem twoStep_pendingMass_two :
    pendingMass twoStepNext (Sum.inr 0) 2 = 0 :=
  pendingMass_of_halted twoStepNext (Sum.inr 0) 2 0 twoStep_runFor_two

/-- **The two-step execution starts with unit pending mass.** -/
private theorem twoStep_pendingMass_zero :
    pendingMass twoStepNext (Sum.inr 0) 0 = 1 := by
  rw [pendingMass_eq_finiteSurvival]
  exact finiteSurvival_zero_running twoStepNext 0

/-- **The two-step execution halts with output `0` at cost `2`.** -/
private theorem twoStep_haltJoint :
    haltJoint twoStepNext (Sum.inr 0) 0 2 = 1 := by
  rw [← haltJoint_eq_runFor_of_le (k := 2) (fuel := 2) (by omega : (2 : ℕ) ≤ 2)]
  rw [twoStep_runFor_two, PMF.pure_apply]
  norm_num

/-- **The two-step execution's truncated ledger records the halt.** -/
private theorem twoStep_truncated_ledger :
    truncatedQueryLedger twoStepNext (Sum.inr 0) 2 (0, 2) = 1 := by
  rw [truncatedQueryLedger_eq_haltJoint_of_le twoStepNext (Sum.inr 0) 2 0 2
    (by omega : (2 : ℕ) ≤ 2)]
  exact twoStep_haltJoint

/-- **Truncating the two-step execution before it halts discards the whole
mass.**  The ledger is empty and the discarded mass is the unit mass. -/
private theorem twoStep_discardedMass_one :
    discardedMass twoStepNext (Sum.inr 0) 1 = 1 := by
  show pendingMass twoStepNext (Sum.inr 0) 1 = 1
  exact twoStep_pendingMass_one

/-- **Truncating the two-step execution after it halts discards nothing.** -/
private theorem twoStep_discardedMass_two :
    discardedMass twoStepNext (Sum.inr 0) 2 = 0 := by
  show pendingMass twoStepNext (Sum.inr 0) 2 = 0
  exact twoStep_pendingMass_two

/-- **The two-step execution's truncated expected query count is two.** -/
private theorem twoStep_truncatedQueryCount :
    truncatedQueryCount twoStepNext (Sum.inr 0) 2 = ((2 : ℕ) : ℝ≥0∞) := by
  show CostedLaw.expectedCost (RandomizedExecution.runFor twoStepNext 2 (Sum.inr 0))
      = ((2 : ℕ) : ℝ≥0∞)
  rw [twoStep_runFor_two]
  simp only [CostedLaw.expectedCost, CostedLaw.expectation_pure]

/-- **The two-step execution never loses a run to the `⊤` branch.** -/
private theorem twoStep_nonterminationMass :
    nonterminationMass twoStepNext (Sum.inr 0) = 0 := by
  rw [nonterminationMass]
  refine le_antisymm ?_ bot_le
  exact (ciInf_le' (fun fuel => pendingMass twoStepNext (Sum.inr 0) fuel) 2).trans
    (twoStep_pendingMass_two.le)

/-- **The truncated and the original execution, on the concrete two-step
instance.**  The truncated ledger keeps the halt, the discarded mass is what
the truncation throws away, the expected query count of the truncated run does
not exceed the unbounded one, and the never-halt mass is paid. -/
private theorem twoStep_ledger_comparison :
    truncatedQueryLedger twoStepNext (Sum.inr 0) 2 (0, 2) = haltJoint twoStepNext (Sum.inr 0) 0 2 ∧
    (∑ o : Fin 1, ∑' k : ℕ, truncatedQueryLedger twoStepNext (Sum.inr 0) 2 (o, k))
        + discardedMass twoStepNext (Sum.inr 0) 2 = 1 ∧
    truncatedQueryCount twoStepNext (Sum.inr 0) 2 ≤ unboundedQueryCount twoStepNext (Sum.inr 0) ∧
    nonterminationMass twoStepNext (Sum.inr 0) ≤ discardedMass twoStepNext (Sum.inr 0) 2 := by
  refine ⟨twoStep_truncated_ledger.trans twoStep_haltJoint.symm, ?_, ?_, ?_⟩
  · exact truncatedLedger_add_discardedMass_eq_one twoStepNext (Sum.inr 0) 2
  · exact truncatedQueryCount_le_unboundedQueryCount twoStepNext (Sum.inr 0) 2
  · rw [twoStep_nonterminationMass, twoStep_discardedMass_two]

/-- **The tail truncation can be charged on the concrete two-step instance.**
The never-halt mass is zero, so truncating at the fuel that covers the halt
discards nothing at all. -/
private theorem twoStep_tail_charge :
    ∃ fuel : ℕ, discardedMass twoStepNext (Sum.inr 0) fuel ≤ (0 : ℝ≥0∞) + 1 := by
  refine ⟨2, ?_⟩
  rw [twoStep_discardedMass_two]
  norm_num

/-- **The two-step execution's unbounded expected query count is at least its
truncated one**, which is two. -/
private theorem twoStep_unbounded_le :
    2 ≤ unboundedQueryCount twoStepNext (Sum.inr 0) := by
  have h := truncatedQueryCount_le_unboundedQueryCount twoStepNext (Sum.inr 0) 2
  rw [twoStep_truncatedQueryCount] at h
  exact h

/-- **The actual alphabet interrogation program is polynomially bounded in
gates and space.**  The resource record is the one of the real program: three gates
per queried coordinate and the input string in bits as workspace. -/
private theorem concrete_interrogation_polyBounded :
    Qatlib.Concepts.ConversionCore.WitnessCompile.AdversaryResources.PolyBounded
      (interrogationResources (n := 3) (a := 4)) :=
  interrogationResources_polyBounded

/-- **The actual alphabet interrogation program makes one query per
coordinate and spends three gates per coordinate.** -/
private theorem concrete_interrogation_counts :
    ∃ (C : Circuit ((Fin 3 × ZMod 4) × (Fin 3 → ZMod 4))),
      IsUnitaryCircuit C ∧ QueryCount C = 3 ∧ GateCount C = 9 ∧
      (interrogationResources (n := 3) (a := 4)).gates = GateCount C :=
  interrogation_actual_program_resources (by decide : (0 : ℕ) < 3)

/-! ## The concrete alphabet-adaptive execution and its ledger -/

namespace AdaptiveExecutionLedger

/-- The **register size** of the concrete instance: four labels. -/
private def cD : ℕ := 4

/-- The **number of adaptive rounds** of the concrete instance. -/
private def cn : ℕ := 6

/-- The **input label** the concrete execution starts from. -/
private def cc₀ : Fin cD := ⟨2, by decide⟩

/-- The **round budget** of the concrete instance: the run uses three rounds of
the six the `AlphabetAdaptive` instance has. -/
private theorem c_budget : cc₀.val + 1 ≤ cn := by decide

/-- **The concrete halting cost is three charged transitions.** -/
private theorem c_haltingCost : adaptiveHaltingCost cc₀ = 3 := by
  decide

/-- **The concrete run halts at the marker label with cost three.**  The run is
the actual kernel of the published `RandomizedExecution` vocabulary, driven by the
concrete alphabet-adaptive instance. -/
private theorem c_ledger :
    RandomizedExecution.runFor (adaptiveUnboundedNext (D := cD)) (adaptiveHaltingCost cc₀)
        (Sum.inr cc₀)
      = PMF.pure (Sum.inl (⟨0, by decide⟩ : Fin cD), adaptiveHaltingCost cc₀) :=
  adaptive_ledger (by decide) cc₀

/-- **The concrete run is at the walked label before the marker.**  After two
charged transitions the run is still running at the label `0`. -/
private theorem c_running :
    RandomizedExecution.runFor (adaptiveUnboundedNext (D := cD)) 2 (Sum.inr cc₀)
      = PMF.pure (Sum.inr (⟨0, by decide⟩ : Fin cD), 2) := by
  have h := adaptive_runFor_running (D := cD) (by decide) cc₀ (j := 2) (by decide)
  norm_num [cc₀] at h
  exact h

/-- **The concrete first-halt mass is one at the marker label and cost three.** -/
private theorem c_haltJoint :
    haltJoint (adaptiveUnboundedNext (D := cD)) (Sum.inr cc₀) (⟨0, by decide⟩ : Fin cD)
      (adaptiveHaltingCost cc₀) = 1 :=
  adaptive_haltJoint (by decide) cc₀

/-- **The concrete never-halt mass is zero:** the run always reaches the marker
label, so the source's `⊤` term is not paid. -/
private theorem c_nontermination :
    nonterminationMass (adaptiveUnboundedNext (D := cD)) (Sum.inr cc₀) = 0 :=
  adaptive_nonterminationMass (by decide) cc₀

/-- **The concrete pending mass vanishes at the halting cost.** -/
private theorem c_pending :
    pendingMass (adaptiveUnboundedNext (D := cD)) (Sum.inr cc₀)
      (adaptiveHaltingCost cc₀) = 0 :=
  adaptive_pendingMass_zero (by decide) cc₀

/-- **The concrete truncation at the halting cost discards nothing.** -/
private theorem c_discarded :
    discardedMass (adaptiveUnboundedNext (D := cD)) (Sum.inr cc₀)
      (adaptiveHaltingCost cc₀) = 0 := by
  show pendingMass (adaptiveUnboundedNext (D := cD)) (Sum.inr cc₀)
    (adaptiveHaltingCost cc₀) = 0
  exact c_pending

/-- **The concrete truncated ledger keeps the whole unit mass.** -/
private theorem c_total :
    (∑ o : Fin cD, ∑' k : ℕ, truncatedQueryLedger (adaptiveUnboundedNext (D := cD))
        (Sum.inr cc₀) (adaptiveHaltingCost cc₀) (o, k)) = 1 := by
  have h := truncatedLedger_add_discardedMass_eq_one
    (adaptiveUnboundedNext (D := cD)) (Sum.inr cc₀) (adaptiveHaltingCost cc₀)
  rw [c_discarded, add_zero] at h
  exact h

/-- **The concrete truncated expected query count is three.** -/
private theorem c_truncatedCount :
    truncatedQueryCount (adaptiveUnboundedNext (D := cD)) (Sum.inr cc₀)
      (adaptiveHaltingCost cc₀) = ((3 : ℕ) : ℝ≥0∞) := by
  show CostedLaw.expectedCost (RandomizedExecution.runFor
      (adaptiveUnboundedNext (D := cD)) (adaptiveHaltingCost cc₀) (Sum.inr cc₀))
      = ((3 : ℕ) : ℝ≥0∞)
  rw [c_ledger]
  simp only [CostedLaw.expectedCost, CostedLaw.expectation_pure]
  have hc : (adaptiveHaltingCost cc₀ : ℝ≥0∞) = (3 : ℝ≥0∞) := by
    rw [c_haltingCost]
    norm_num
  rw [hc]
  rfl

/-- **The concrete adaptive path of queried coordinates is `2, 1, 0`.**  The
coordinate of a round is chosen by the classical outcome of that round's
instrument, so the path depends on the input label. -/
private theorem c_coordinatePath :
    (adaptiveCoordinate (n := cn) (D := cD) (by decide) cc₀).val = 2 ∧
      (adaptiveCoordinate (n := cn) (D := cD) (by decide) (⟨1, by decide⟩ : Fin cD)).val = 1 ∧
      (adaptiveCoordinate (n := cn) (D := cD) (by decide) (⟨0, by decide⟩ : Fin cD)).val = 0 := by
  simp [adaptiveCoordinate, cc₀, cD, cn]

/-- **The concrete instance is a correct alphabet-adaptive execution** with
six rounds, each carrying the real computational-basis measurement. -/
private theorem c_correct :
    Qatlib.Concepts.ConversionCore.WitnessCompile.AlphabetAdaptive.Correct
      (adaptiveAlphabetExecution (n := cn) (D := cD) (a := 4) (hn := by decide)) :=
  adaptiveAlphabetExecution_correct (by decide) (by decide) (by decide)

/-- **The concrete rounds carry the real measurement instrument.** -/
private theorem c_instrument :
    ((adaptiveAlphabetExecution (n := cn) (D := cD) (a := 4) (hn := by decide)).round
      ⟨0, by decide⟩).inst = Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument :=
  adaptive_round_instrument_is_projective (by decide) ⟨0, by decide⟩

/-- **The concrete instance's round count is the actual interrogation program's
query count.** -/
private theorem c_rounds :
    (adaptiveAlphabetExecution (n := cn) (D := cD) (a := 4) (hn := by decide)).rounds = cn := by
  obtain ⟨_C, _hq, hr⟩ := adaptive_execution_rounds_eq_interrogation_queries
    (n := cn) (a := 4) (by decide)
  exact hr

end AdaptiveExecutionLedger

end VariableRoundLedger

end PvmPurification

namespace NativeMachineUniformity

/-! ## The native machine of the actual interrogation program -/

/-- The concrete alphabet arity: three interrogation symbols. -/
private def cA : ℕ := 3

/-- The concrete number of queried coordinates: four. -/
private def cN : ℕ := 4

/-- The concrete interrogation input: the symbol of each queried coordinate. -/
private def cSymbols : Fin cN → Fin cA := fun j => ⟨j.val % cA, Nat.mod_lt _ (by decide)⟩

/-- The concrete interrogation word fed to the native machine. -/
private def cWord : List (Option (Fin cA)) := interrogationWord cN cSymbols

/-- **The concrete interrogation word carries four symbols** — one per queried
coordinate. -/
private theorem c_length : cWord.length = 4 := by
  have h := interrogationWord_length cN cSymbols
  simp only [cN] at h
  exact h

/-- **The concrete native machine halts on the concrete interrogation word at
exactly time four.**  The machine has read the whole word when it halts. -/
private theorem c_halts_at_four :
    BitMachineHaltsAt ((scanFamily (a := cA)).machine cN) cWord 4 := by
  have h := interrogation_native_halts_at_length cSymbols
  simpa only [cWord, cN] using h

/-- **The concrete native machine halts nowhere before time four.** -/
private theorem c_not_before :
    ∀ t : ℕ, t < 4 → ¬ BitMachineHaltsAt ((scanFamily (a := cA)).machine cN) cWord t := by
  intro t ht h
  have h' : BitMachineHaltsAt ((scanFamily (a := cA)).machine cN)
      (interrogationWord cN cSymbols) t := by
    simpa only [cWord] using h
  have h1 := interrogation_native_halts_only_at_length cSymbols h'
  simp only [cN] at h1
  omega

/-- **The native machine family is uniformly polynomial time.** -/
private theorem c_uniform : (scanFamily (a := cA)).UniformPolyTime :=
  scanFamily_uniformPolyTime

/-- **The uniform bound of the native machine family is at least linear.**
The polynomial `1 · len¹ + 1` covers the four-symbol word; the constant
polynomial `1 · len⁰ + 1 = 2` does not, because the machine needs four
transitions to read the four-symbol word. -/
private theorem c_forces_linear :
    ∀ len : ℕ, len ≤ 1 * len ^ 1 + 1 := by
  exact scanFamily_uniformPolyTime_forces_linear (a := cA) (c := 1) (k := 1) (by decide) (by
    intro len input hlen
    obtain ⟨t, ht, hh⟩ := scan_halts_at_some input
    refine ⟨t, ?_, hh⟩
    simp only [Nat.one_mul, Nat.pow_one]
    omega)

/-- **The concrete bound numbers**: the constant polynomial `2` is below the
machine's concrete halting time `4`, the linear polynomial `5` is above it. -/
private theorem c_bound_numbers :
    (1 : ℕ) * 4 ^ 0 + 1 = 2 ∧ 1 * 4 ^ 1 + 1 = 5 ∧ 2 < 4 ∧ 4 ≤ 5 := by
  norm_num

/-- **The degenerate native machine reads nothing**: it halts at time zero on
the concrete word and nowhere else.  It cannot discharge the source's
uniformity clause on its own. -/
private theorem c_degenerate :
    BitMachineHaltsAt (degenerateMachine (Γ := Option (Fin cA)) (Λ := Fin 1)) cWord 0 ∧
      ¬ (BitMachineHaltsAt (degenerateMachine (Γ := Option (Fin cA)) (Λ := Fin 1)) cWord 1) := by
  refine ⟨degenerateMachine_halts_at_zero cWord, ?_⟩
  intro h
  have h1 := (degenerateMachine_halts_only_at_zero cWord 1).mp h
  omega

/-- **The concrete integer bit ledger**: a three-symbol alphabet over four
coordinates costs eight bits — exactly the interrogation program's input bit
length and its workspace. -/
private theorem c_bits :
    nativeInputBits (n := 4) (a := 3) = 8 ∧
      (interrogationResources (n := 4) (a := 3)).inputLen = 8 ∧
      (interrogationResources (n := 4) (a := 3)).space = 8 := by
  have h1 : nativeInputBits (n := 4) (a := 3) = 8 := by
    simp only [nativeInputBits, alphabetSymbolBits]
    decide
  have h2 := nativeInputBits_eq_interrogation_inputLen (n := 4) (a := 3)
  have h3 := nativeInputBits_eq_interrogation_space (n := 4) (a := 3)
  exact ⟨h1, h2.symm ▸ h1, h3.symm ▸ h1⟩

/-- **The native machine's transition count is the interrogation program's
query count**: the concrete program issues four queries and charges twelve
gates, and the native machine reads the same four coordinates. -/
private theorem c_queries :
    ∃ (C : Circuit ((Fin 4 × ZMod 3) × (Fin 4 → ZMod 3))),
      IsUnitaryCircuit C ∧ QueryCount C = 4 ∧ GateCount C = 12 ∧
      (interrogationResources (n := 4) (a := 3)).gates = 12 ∧
      BitMachineHaltsAt ((scanFamily (a := cA)).machine 4) cWord 4 := by
  obtain ⟨C, hC, hq, hg, hr, hh⟩ :=
    interrogation_native_queries_eq_program (n := 4) (a := 3) (by decide) cSymbols
  refine ⟨C, hC, hq, hg, hr.trans hg, ?_⟩
  exact hh

end NativeMachineUniformity


/-! ## Concrete instance: an actual general-alphabet conversion program -/

/-- **The concrete general-alphabet instance.**  Two points, one query
coordinate, and the symbol of that coordinate *is* the point — so the single
filter separates the two points and nothing else. -/
private def convInput : Fin 2 → Fin 1 → Fin 2 := fun x _ => x

/-- The source state family: the same pure state at both points. -/
private def convRho : Fin 2 → QState (Fin 2) := fun _ => Ket 0

/-- The target state family: the point itself. -/
private def convSigma : Fin 2 → QState (Fin 2) := fun x => Ket x

/-- **The Gram difference of the concrete instance is exactly the cross
filter.**  The source family's Gram matrix is the all-ones matrix, the target
family's is the identity, and their difference is the indicator of the
separated pairs — which is the filter of the coordinate whose symbol is the
point.  This is the computation that makes the conversion value finite. -/
private theorem conv_gram_eq_filter :
    ∀ r s : Fin 2,
      (gramStateMatrix convRho - gramStateMatrix convSigma) r s
        = genFilterDelta convInput 0 r s := by
  intro r s
  have hrho : ∀ x y : Fin 2, Qatlib.Foundations.PureStateMath.Inner (convRho x) (convRho y) = (1 : ℂ) := by
    intro x y
    simp [convRho, inner_ket_ket]
  have hsigma : ∀ x y : Fin 2, Qatlib.Foundations.PureStateMath.Inner (convSigma x) (convSigma y)
      = if x = y then (1 : ℂ) else 0 := by
    intro x y
    simp [convSigma, inner_ket_ket]
  by_cases h : r = s
  · subst h
    simp only [gramStateMatrix, Matrix.sub_apply]
    rw [hrho, hsigma, ite_eq_left rfl]
    simp [genFilterDelta, convInput]
  · simp only [gramStateMatrix, Matrix.sub_apply]
    rw [hrho, hsigma, ite_eq_right h]
    simp [genFilterDelta, convInput, h]

/-- The certificate witness of the concrete instance: the single coordinate
carries the unit mass at the first index of the one-dimensional witness
space. -/
private def convU : Fin 1 → Fin 2 → Fin 1 → ℂ := fun _ _ q => if q = 0 then 1 else 0

/-- The right-hand witness of the concrete instance. -/
private def convV : Fin 1 → Fin 2 → Fin 1 → ℂ := fun _ _ q => if q = 0 then 1 else 0

/-- **The concrete certificate of the instance.**  The witness has one unit of
row mass and one unit of column mass — the budget `1` — and it reproduces the
Gram difference exactly: the two separated pairs get the unit inner product,
the two equal pairs get nothing because the filter vanishes there. -/
private theorem conv_certificate :
    gramFilteredCert (gramStateMatrix convRho - gramStateMatrix convSigma)
      (genFilterDelta convInput) 1 := by
  refine ⟨Fin 1, inferInstance, convU, convV, ?_, ?_, ?_⟩
  · intro x
    simp [convU]
  · intro y
    simp [convV]
  · intro x y
    rw [conv_gram_eq_filter]
    simp [convU, convV, dotProduct]

/-- **The concrete conversion value is finite and at most `1`.**  The
general-alphabet cross-filtered `γ₂` of the instance is bounded by the
certificate above — the value is *computed*, not assumed. -/
private theorem conv_value_le :
    gramCrossFilteredGamma2 convInput convRho convSigma ≤ ENNReal.ofReal 1 := by
  rw [gramCrossFilteredGamma2]
  exact filteredGamma2_le_of_gramFilteredCert conv_certificate

/-- **The bridge holds on the concrete instance.**  The source's own
rectangular state-conversion value of the concrete Gram difference is the
cross-filtered `γ₂` — the two are one number. -/
private theorem conv_bridge :
    Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceRectValue
        (gramStateMatrix convRho - gramStateMatrix convSigma)
        (Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceAlphabetDelta convInput)
      = crossFilteredGamma2 convInput (gramStateMatrix convRho - gramStateMatrix convSigma) := by
  exact sourceRectValue_eq_crossFilteredGamma2 convInput _

/-- **The actual conversion program of the concrete instance.**  One legal
source word, the source's polynomial query ledger in the witness budget `1`
and the tolerance `1/4`, the coherent overlap endpoint `√(1−1/4)` and the
whole-register error bound `4·(1/4)` — all of them consequences of the single
value hypothesis, not extra inputs. -/
private theorem conv_program :
    AlphabetConversionProgram 1 1 convInput convRho convSigma 1 (1/4) := by
  refine general_alphabet_conversion_program convInput convRho convSigma 1 (1/4) ?_ ?_ ?_ ?_ ?_
  · intro x
    simp only [convRho, convSigma]
    exact ⟨normalized_ket 0, normalized_ket x⟩
  · norm_num
  · exact conv_value_le
  · norm_num
  · norm_num

/-- **The concrete program, spelled out.**  The word is legal, it pays at most
`c · ⌈1 · log(8) / (1/4)²⌉` queries for some positive constant `c`, and on the
degenerate side neither the zero-budget nor the zero-coordinate nor the
zero-alphabet clause fires on this instance. -/
private theorem conv_program_concrete :
    ∃ (c : ℕ), 0 < c ∧ ∃ (r : ℕ) (hr : 0 < r)
        (C : Qatlib.Concepts.GramQueryCore.LowerBoundTools.SourceWord
          (Qatlib.Concepts.GramQueryCore.LowerBoundTools.SourceSpace 1 1 (Fin 2) r)),
      Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceWordLegal C ∧
      Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceWordCalls C
        ≤ c * Nat.ceil ((1 : ℝ) * Real.log (2 / ((1 : ℝ) / 4)) / ((1 : ℝ) / 4)^2) ∧
      (((1 : ℝ) = 0 ∨ 1 = 0 ∨ 1 = 0) →
        Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceWordCalls C = 0) ∧
      (∀ x, (∑ p, star ((Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceWordMatrix
            (Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceAlphabetOracle convInput x) C *ᵥ
          Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceClean 1 1 r hr false (convRho x)) p) *
          Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceClean 1 1 r hr true (convSigma x) p).re
            ≥ Real.sqrt (1 - (1 : ℝ) / 4)) ∧
      ((1 : ℝ) / 4 ≤ 1 → ∀ x, ‖toEuclidean_fromVec
          (Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceWordMatrix
            (Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceAlphabetOracle convInput x) C *ᵥ
          Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceClean 1 1 r hr false (convRho x) -
          Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceClean 1 1 r hr true (convSigma x))‖
            < 4 * ((1 : ℝ) / 4)) := by
  simpa only [AlphabetConversionProgram] using conv_program

/-- **The concrete degenerate instance.**  A coordinate whose symbol does not
depend on the point separates nothing; the cross-filtered `γ₂` is `⊤`,
the source's own state-conversion value is `⊤` as well, and there is no
witness budget and therefore no conversion program. -/
private def degenerateInput : Fin 2 → Fin 1 → Fin 2 := fun _ _ => 0

/-- The degenerate instance's difference is nonzero, so it is a genuine
instance and not the empty difference. -/
private theorem degenerate_nonzero :
    ∃ x y : Fin 2,
      (gramStateMatrix convRho - gramStateMatrix convSigma) x y ≠ 0 := by
  refine ⟨0, 1, ?_⟩
  rw [conv_gram_eq_filter]
  norm_num [genFilterDelta, convInput]

/-- **The degenerate instance admits no conversion program.** -/
private theorem degenerate_no_program :
    crossFilteredGamma2 degenerateInput (gramStateMatrix convRho - gramStateMatrix convSigma) = ⊤ ∧
      ¬ ∃ W : ℝ, Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceRectValue
          (gramStateMatrix convRho - gramStateMatrix convSigma)
          (Qatlib.Concepts.GramQueryCore.LowerBoundTools.sourceAlphabetDelta degenerateInput)
            ≤ ENNReal.ofReal W := by
  refine degenerate_no_conversion_program degenerateInput
    (gramStateMatrix convRho - gramStateMatrix convSigma) ?_ degenerate_nonzero
  intro j
  ext x y
  norm_num [genFilterDelta, degenerateInput]
end Qatlib.Tests.GeneralAdversaryRegression
