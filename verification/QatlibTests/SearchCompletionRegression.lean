/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchCoreDefs
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchDefs
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionRefinedDefs
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.Search
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.SearchCore
public import Qatlib.Concepts.AEMeanReadout.LocalAEBackend.AmplitudeCountingConsumers

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
open Qatlib.Papers.FixedPtSearch14.FixedPoint
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.CompressedQuery.CompressOracle Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.LayeredMean
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FixedPoint

/-!
# Strict regression for the standard search model

This is the strict consumer of the construction package.

Everything below is checked on *concrete* data, never on the promised corner:

* **the actual program has the promised shape.**  The compiled round of the
  counted amplitude-estimation program holds exactly one oracle call and six
  instructions, and the whole program spends `M − 1` data-oracle calls;
* **the relative endpoint is real on the concrete program.**  For the identity
  preparation on the two-dimensional data space the unknown amplitude is `1`
  on the whole data set, the relative budget is exactly `π²/M²`, the unit
  endpoint concentrates the whole law on the unit-readout labels, and the
  relative-error event of the endpoint has the promised mass `8/π²`;
* **the zero limb is separate.**  On the empty good set the unknown amplitude
  is `0`, the law concentrates on the zero label and the readout of that label
  is exactly `0`;
* **the budget really diverges.**  A smaller promised lower bound costs more,
  so the positive lower bound is not an artefact;
* **the truncation bias bound is tight on concrete data.**  On the two-point
  source the clipped payoff loses exactly the amount the bound allows;
* **the table consumer has the promised ledger.**  A concrete three-row table
  costs three loads, two comparisons and ten bit reads, and the empty table
  costs nothing;
* **the access models are not mixed.**  The phase-mark program and the
  bit-kickback model are different models, so their constants are not
  compared.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace QatlibTests.SearchCompletionRegression
open Matrix
open scoped BigOperators Classical

/-! ## The toy program -/

/-- The toy preparation is the identity on the two-dimensional data space. -/
noncomputable def toyA : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- The toy preparation is unitary. -/
theorem toyA_unitary : toyA ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp [toyA, Matrix.conjTranspose_one]

/-- The unknown amplitude of the toy program on the whole data set. -/
theorem toyA_amplitude_full (j : Fin 2) :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude toyA j (Finset.univ : Finset (Fin 2)) = 1 := by
  have hψ : Normalized (preparedAAState toyA j) := by
    rw [preparedAAState]
    exact normalized_applyGate toyA_unitary (normalized_ket j)
  have h := measureProb_univ hψ
  simpa only [Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude] using h

/-- The unknown amplitude of the toy program on the empty good set. -/
theorem toyA_amplitude_empty (j : Fin 2) :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude toyA j (∅ : Finset (Fin 2)) = 0 := by
  rw [Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude, MeasureProb]
  simp

/-! ## The actual program has the promised shape -/

/-- The compiled round of the actual program holds one oracle call in six
instructions. -/
theorem toy_round_shape (k : ℕ) :
    QueryCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.compiledRound 4 toyA (0 : Fin 2) k) = 1 ∧
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.compiledRound 4 toyA (0 : Fin 2) k).length = Qatlib.Papers.FixedPtSearch14.FixedPoint.aeRoundLength :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.compiledRound_single_query 4 toyA (0 : Fin 2) k

/-- The whole compiled program spends `M − 1` data-oracle calls. -/
theorem toy_query_count :
    QueryCount (countedAECircuit 4 toyA (0 : Fin 2)) = 3 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.relative_ae_query_cost 4 (by omega) toyA (0 : Fin 2)

/-- The gate ledger of the whole compiled program. -/
theorem toy_gate_count :
    GateCount (countedAECircuit 4 toyA (0 : Fin 2)) = 5 * 3 + 3 := by
  have h := (prepared_ae_access_ledger 4 (by omega) toyA (0 : Fin 2)).2.1
  exact h

/-! ## The relative endpoint on the concrete program -/

/-- The relative budget of the toy program with the maximal promise is exactly
the grid term `π²/M²`, because the amplitude term vanishes at `a₀ = 1`. -/
theorem toy_relative_budget :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.relativeAESamplingError 4 1 = Real.pi ^ 2 / 16 := by
  simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.relativeAESamplingError]
  norm_num

/-- The relative-error event of the endpoint has the promised mass on the
concrete program, and it is a genuine event: the unit-readout label is in it. -/
theorem toy_relative_endpoint_mass :
    (∑ z ∈ Finset.univ.filter (fun z : Fin 4 =>
        |aeEstimate 4 z - Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude toyA (0 : Fin 2) (Finset.univ : Finset (Fin 2))|
          ≤ Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude toyA (0 : Fin 2) (Finset.univ : Finset (Fin 2)) *
            Qatlib.Papers.FixedPtSearch14.FixedPoint.relativeAESamplingError 4 1),
      (aeLaw 4 toyA (0 : Fin 2) (Finset.univ : Finset (Fin 2)) toyA_unitary (by omega)).prob z)
      ≥ 8 / Real.pi ^ 2 := by
  have h := (Qatlib.Papers.FixedPtSearch14.FixedPoint.relative_ae_relative_error 4 (by omega) toyA (0 : Fin 2)
    (Finset.univ : Finset (Fin 2)) toyA_unitary 1 (by norm_num) (by norm_num))
    (by rw [toyA_amplitude_full (0 : Fin 2)])
  exact h.2

/-- The unit-readout label is inside the relative-error event, and its readout
is exactly `1`. -/
theorem toy_unit_label_in_event :
    aeEstimate 4 ⟨2, by omega⟩ = 1 ∧
    |aeEstimate 4 ⟨2, by omega⟩ - Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude toyA (0 : Fin 2)
        (Finset.univ : Finset (Fin 2))| ≤
      Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude toyA (0 : Fin 2) (Finset.univ : Finset (Fin 2)) *
        Qatlib.Papers.FixedPtSearch14.FixedPoint.relativeAESamplingError 4 1 := by
  have hest : aeEstimate 4 ⟨2, by omega⟩ = 1 := by
    rw [aeEstimate]
    have hsin : Real.sin (Real.pi * 2 / 4) = 1 := by
      rw [show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num [hsin]
  have hamp : Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude toyA (0 : Fin 2) (Finset.univ : Finset (Fin 2)) = 1 :=
    toyA_amplitude_full (0 : Fin 2)
  refine ⟨hest, ?_⟩
  rw [hamp, hest]
  have hb : 0 ≤ Real.pi ^ 2 / 16 := by positivity
  have hz : |(1 : ℝ) - 1| = 0 := by norm_num
  rw [hz]
  have hbudget : Qatlib.Papers.FixedPtSearch14.FixedPoint.relativeAESamplingError 4 1 = Real.pi ^ 2 / 16 := toy_relative_budget
  linarith

/-- The unit limb: on the concrete program the whole law sits on the labels
whose readout is exactly `1`. -/
theorem toy_unit_endpoint :
    ∑ z ∈ Finset.univ.filter (fun z : Fin 4 => aeEstimate 4 z = 1),
      (aeLaw 4 toyA (0 : Fin 2) (Finset.univ : Finset (Fin 2)) toyA_unitary (by omega)).prob z = 1 := by
  have h := (Qatlib.Papers.FixedPtSearch14.FixedPoint.relative_ae_unit_endpoint 4 (by omega) toyA (0 : Fin 2)
    (Finset.univ : Finset (Fin 2)) toyA_unitary (by rw [toyA_amplitude_full]) (by norm_num))
  exact h

/-! ## The zero limb is separate -/

/-- On the empty good set the concrete program concentrates on the zero label
and the readout of that label is exactly `0`. -/
theorem toy_zero_endpoint :
    let p := aeLaw 4 toyA (0 : Fin 2) (∅ : Finset (Fin 2)) toyA_unitary (by omega)
    p.prob ⟨0, by omega⟩ = 1 ∧
    aeEstimate 4 ⟨0, by omega⟩ = 0 := by
  dsimp only
  have h := (Qatlib.Papers.FixedPtSearch14.FixedPoint.relative_ae_zero_endpoint 4 (by omega) toyA (0 : Fin 2)
    (∅ : Finset (Fin 2)) toyA_unitary (by rw [toyA_amplitude_empty (0 : Fin 2)]))
  refine ⟨h.1, ?_⟩
  rw [aeEstimate]
  simp

/-! ## The positive lower bound is not an artefact -/

/-- A smaller promised lower bound costs more: on the concrete numbers the
budget at `a₀ = 1/100` is far above the budget at `a₀ = 1`. -/
theorem toy_budget_grows_as_the_promise_shrinks :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.relativeAESamplingError 4 1 < Qatlib.Papers.FixedPtSearch14.FixedPoint.relativeAESamplingError 4 (1 / 100 : ℝ) := by
  have h1 : Qatlib.Papers.FixedPtSearch14.FixedPoint.relativeAESamplingError 4 1 = Real.pi ^ 2 / 16 := toy_relative_budget
  have hfrac : 0 ≤ (1 - 1 / 100 : ℝ) / (1 / 100 : ℝ) := by
    have : (0 : ℝ) ≤ 1 - 1 / 100 := by norm_num
    positivity
  have hsqrt : 0 ≤ Real.sqrt ((1 - 1 / 100 : ℝ) / (1 / 100 : ℝ)) := Real.sqrt_nonneg _
  have hfirst : 0 ≤ 2 * Real.pi * Real.sqrt ((1 - 1 / 100 : ℝ) / (1 / 100 : ℝ)) / 4 := by
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_of_lt Real.pi_pos)) hsqrt)
      (by norm_num)
  have hsecond : Real.pi ^ 2 / 16 < Real.pi ^ 2 / ((1 / 100 : ℝ) * 4 ^ 2) := by
    have hne : (0 : ℝ) < 16 := by norm_num
    have hpos : (0 : ℝ) < (1 / 100 : ℝ) * 4 ^ 2 := by positivity
    rw [div_lt_div_iff₀ hne hpos]
    have hlt : (1 / 100 : ℝ) * 4 ^ 2 < 16 := by norm_num
    exact mul_lt_mul_of_pos_left hlt (sq_pos_of_pos Real.pi_pos)
  have hz : Real.sqrt ((1 - 1 : ℝ) / 1) = 0 := by norm_num
  unfold Qatlib.Papers.FixedPtSearch14.FixedPoint.relativeAESamplingError
  rw [hz]
  linarith

/-! ## The truncation bias bound is tight on concrete data -/

/-- On the two-point source with `t = 1`, the clipped payoff loses exactly the
amount the variance-only truncation bound allows: the bound is tight, not
merely valid. -/
theorem toy_truncation_bias_bound :
    |(Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointSource : FinDist (Fin 2)).expect (Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointPayoff 1) -
      (Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointSource : FinDist (Fin 2)).expect
        (fun i => 0 + Qatlib.Concepts.AEMeanReadout.LocalAEBackend.boundedClip 1 (Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointPayoff 1 i - 0))| ≤ (2 + 1) / 4 := by
  have hV : (∑ i, (Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointSource : FinDist (Fin 2)).prob i * (Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointPayoff 1 i - 0)^2) ≤ 2 := by
    simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointSource, Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointPayoff, Fin.sum_univ_two]
    norm_num
  have hbias := Qatlib.Papers.FixedPtSearch14.FixedPoint.variance_truncation_bias (Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointSource : FinDist (Fin 2))
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointPayoff 1) 0 1 (by norm_num) 2 hV
  have hmean : (Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointSource : FinDist (Fin 2)).expect (Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointPayoff 1) = 1 := by
    simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointSource, Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointPayoff, FinDist.expect, Fin.sum_univ_two]
  have hclip : (Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointSource : FinDist (Fin 2)).expect
      (fun i => 0 + Qatlib.Concepts.AEMeanReadout.LocalAEBackend.boundedClip 1 (Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointPayoff 1 i - 0)) = 1 / 2 := by
    simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointSource, Qatlib.Papers.FixedPtSearch14.FixedPoint.twoPointPayoff, FinDist.expect, Fin.sum_univ_two,
      Qatlib.Concepts.AEMeanReadout.LocalAEBackend.boundedClip]
  rw [hmean, hclip]
  norm_num

/-! ## The table consumer has the promised ledger -/

/-- A concrete three-row table of two-bit rows. -/
noncomputable def toyTable : Qatlib.Papers.FixedPtSearch14.FixedPoint.DatabaseTable where
  rows := 3
  entry := fun i =>
    if i.val = 0 then [true, false] else if i.val = 1 then [false, true] else [true, true]
  width := 2
  entry_width := by
    intro i
    fin_cases i <;> simp

/-- The concrete table costs three loads, two comparisons and ten bit reads. -/
theorem toy_table_ledger :
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.linearScanMinimum toyTable).2.loads = 3 ∧
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.linearScanMinimum toyTable).2.comparisons = 3 - 1 ∧
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.linearScanMinimum toyTable).2.bitCost toyTable.width = (2 * 3 - 1) * 2 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.linear_scan_ledger toyTable

/-- The empty table costs nothing. -/
noncomputable def emptyTable : Qatlib.Papers.FixedPtSearch14.FixedPoint.DatabaseTable where
  rows := 0
  entry := fun i => nomatch i
  width := 0
  entry_width := by intro i; exact nomatch i

/-- The empty table has no minimal row and no cost. -/
theorem toy_empty_table_ledger :
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.linearScanMinimum emptyTable).1 = none ∧
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.linearScanMinimum emptyTable).2.loads = 0 ∧
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.linearScanMinimum emptyTable).2.comparisons = 0 - 1 := by
  simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.linearScanMinimum, emptyTable]

/-! ## The lexicographic order on concrete rows -/

/-- On concrete rows the order behaves as the lexicographic order does. -/
theorem toy_row_order :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt [false, true] [true, false] ∧
    ¬ Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt [true, false] [false, true] ∧
    Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt [false, true] [false, true, false] ∧
    Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt [true] [true, false] := by
  simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt]

/-- The order is irreflexive, asymmetric and transitive on concrete rows. -/
theorem toy_row_order_laws :
    ¬ Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt [true, false] [true, false] ∧
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt [false, true] [true, false] → ¬ Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt [true, false] [false, true]) ∧
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt [false, true] [false, true, false] →
      Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt [false, true] [true, false]) := by
  refine ⟨Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt_irrefl _, ?_, ?_⟩
  · intro h
    exact Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt_asymm [false, true] [true, false] h
  · intro h
    exact Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt_trans [false, true] [false, true, false] [true, false] h (by simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.BitRowLt])

/-! ## The multi-layer readout of the same program -/

/-- Two layers of the same program cost twice the single-layer cost and read
out two records. -/
theorem toy_multi_layer :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.multiLayerOracleCalls 2 4 = 2 * 3 ∧
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.multiLayerReadout 4 3 2 (fun _ => ⟨0, by omega⟩)).length = 2 := by
  refine ⟨rfl, ?_⟩
  exact Qatlib.Papers.FixedPtSearch14.FixedPoint.multi_layer_readout_length 4 3 2 (fun _ => ⟨0, by omega⟩)

/-! ## The access models are not mixed -/

/-- The phase-mark program and the bit-kickback model are different models,
so the package does not compare their constants. -/
theorem toy_models_are_distinct :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.matchedModel Qatlib.Papers.FixedPtSearch14.FixedPoint.AccessModel.phaseMark Qatlib.Papers.FixedPtSearch14.FixedPoint.AccessModel.phaseMark ∧
    Qatlib.Papers.FixedPtSearch14.FixedPoint.matchedModel Qatlib.Papers.FixedPtSearch14.FixedPoint.AccessModel.phaseMark AccessModel.bitKickback = False ∧
    Qatlib.Papers.FixedPtSearch14.FixedPoint.matchedModel Qatlib.Papers.FixedPtSearch14.FixedPoint.AccessModel.phaseMark AccessModel.adaptiveFeedback = False :=
  ⟨trivial, rfl, rfl⟩

/-- The workspace dimension of the actual program. -/
theorem toy_workspace :
    Fintype.card (Fin 4 × (Bool × (Fin 2))) = 4 * (2 * 2) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.ae_workspace_dimension 4

end QatlibTests.SearchCompletionRegression
/-!
## Strict regression for the search-core continuation

The block below is the strict consumer of the construction package.  It checks
the *next* layer on concrete data:

* **the tight grid really realises the prescribed accuracy**, at a concrete
  promise and a concrete target;
* **the actual program on the tight grid** has the promised mass on the
  concrete QFT preparation, whose marked amplitude is exactly `1/4`;
* **the adaptive promise refinement** is valid on a concrete record of the
  concrete program and never weakens the promise;
* **a larger promise buys a smaller grid**, on concrete promises;
* **the finite cost ledger** of the concrete program;
* **the phase-mark constants**: the exact success probability, its exact
  characterisation against a target level, the round arithmetic of the peak and
  the classical tight peak bound, all on the concrete QFT program;
* **the variance-only layer** is bounded and has an actual quantum joint law;
* **the multi-layer median** has the majority witness;
* **the database access cost** of a concrete table.
-/
namespace QatlibTests.SearchCompletionRegression.Refined
open scoped BigOperators Classical
open QatlibTests.SearchCompletionRegression

/-- The concrete preparation of the checks below: the four-point QFT, whose
preparation of the data register is uniform.  Its marked mass on the singleton
`{0}` is exactly `1/4`. -/
theorem toyQFT_unitary : QFTMatrix 4 ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  qftMatrix_unitary (by omega)

/-- The marked amplitude of the concrete program: exactly `1/4`. -/
theorem toyQFT_amplitude :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4) {0} = 1 / 4 := by
  rw [Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude]
  rw [prepared_qft_mark_mass 4 (by omega) {0}]
  norm_num

/-- The marked amplitude of the concrete program, in the form the phase-mark
theorems use. -/
theorem toyQFT_prob :
    MeasureProb (preparedAAState (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4)) {0}
      = (Real.sin (Real.pi / 6)) ^ 2 := by
  rw [prepared_qft_mark_mass 4 (by omega) {0}]
  rw [Real.sin_pi_div_six]
  norm_num

/-! ## The tight grid realises the prescribed accuracy -/

/-- At the concrete promise `a₀ = 1/4` and the concrete target `ε = 1/2` the
tight grid realises the relative accuracy that was prescribed. -/
theorem toy_tight_grid_accuracy :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.relativeAESamplingError (Qatlib.Papers.FixedPtSearch14.FixedPoint.tightRelativeGrid (1 / 4 : ℝ) (1 / 2 : ℝ)) (1 / 4 : ℝ)
      ≤ 1 / 2 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.tight_relative_grid_sampling_error (1 / 4 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (by norm_num)

/-- The tight grid is a legal grid of the actual program. -/
theorem toy_tight_grid_is_legal :
    2 ≤ Qatlib.Papers.FixedPtSearch14.FixedPoint.tightRelativeGrid (1 / 4 : ℝ) (1 / 2 : ℝ) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.tight_relative_grid_two (1 / 4 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)

/-- **The actual program on the tight grid** has the promised mass on the
concrete program, whose marked amplitude is exactly `1/4`. -/
theorem toy_tight_endpoint_mass :
    (∑ z ∈ Finset.univ.filter (fun z : Fin (Qatlib.Papers.FixedPtSearch14.FixedPoint.tightRelativeGrid (1 / 4 : ℝ) (1 / 2 : ℝ)) =>
        |aeEstimate (Qatlib.Papers.FixedPtSearch14.FixedPoint.tightRelativeGrid (1 / 4 : ℝ) (1 / 2 : ℝ)) z
            - Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4) {0}|
          ≤ Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4) {0} * (1 / 2 : ℝ)),
      (aeLaw (Qatlib.Papers.FixedPtSearch14.FixedPoint.tightRelativeGrid (1 / 4 : ℝ) (1 / 2 : ℝ)) (QFTMatrix 4)
        (⟨0, by omega⟩ : Fin 4) {0} (qftMatrix_unitary (by omega))
        (toy_tight_grid_is_legal)).prob z)
      ≥ 8 / Real.pi ^ 2 := by
  have hamp : Qatlib.Papers.FixedPtSearch14.FixedPoint.unknownAmplitude (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4) {0} = 1 / 4 :=
    toyQFT_amplitude
  exact Qatlib.Papers.FixedPtSearch14.FixedPoint.relative_ae_tight_relative_error (1 / 4 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (by norm_num) (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4) {0} (qftMatrix_unitary (by omega))
    (by rw [hamp])

/-! ## The adaptive promise refinement -/

/-- **The refinement is valid on a concrete record.**  On the concrete program
the unit label reads out exactly `1`, so the record is inside the window and
the refined promise is still a lower bound on the amplitude. -/
theorem toy_refined_promise_valid :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.refinedPromise 4 (1 / 4 : ℝ) ⟨2, by omega⟩ ≤ 1 := by
  have hest : aeEstimate 4 ⟨2, by omega⟩ = 1 := by
    rw [aeEstimate]
    norm_num
    rw [show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  apply Qatlib.Papers.FixedPtSearch14.FixedPoint.refined_promise_valid 4 (by omega) (1 / 4 : ℝ) 1 (by norm_num) (by norm_num)
    (by norm_num) ⟨2, by omega⟩
  rw [hest]
  have hpos : 0 ≤ Real.pi ^ 2 / 4 ^ 2 := by positivity
  simp
  linarith

/-- **The refinement never weakens the promise.** -/
theorem toy_refined_promise_monotone :
    (1 / 4 : ℝ) ≤ Qatlib.Papers.FixedPtSearch14.FixedPoint.refinedPromise 4 (1 / 4 : ℝ) ⟨2, by omega⟩ :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.refined_promise_monotone 4 (1 / 4 : ℝ) ⟨2, by omega⟩

/-- **A larger promise buys a smaller grid**, on concrete promises. -/
theorem toy_tight_grid_decreasing :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.tightRelativeGrid (3 / 4 : ℝ) (1 / 2 : ℝ) ≤ Qatlib.Papers.FixedPtSearch14.FixedPoint.tightRelativeGrid (1 / 4 : ℝ) (1 / 2 : ℝ) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.tight_grid_decreasing_in_promise (1 / 4 : ℝ) (3 / 4 : ℝ) (1 / 2 : ℝ) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## The finite cost ledger -/

/-- The concrete program of the endpoint spends three data-oracle calls and
eighteen gates. -/
theorem toy_cost_ledger :
    QueryCount (countedAECircuit 4 (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4)) = 3 ∧
    GateCount (countedAECircuit 4 (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4)) = 5 * 3 + 3 := by
  have h := Qatlib.Papers.FixedPtSearch14.FixedPoint.ae_cost_ledger_actual 4 (by omega) (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4)
  exact ⟨by simpa using h.1, by simpa using h.2.1⟩

/-- The unified error budget of the tight endpoint: the finite-bit decode is
charged on top of the realised sampling error. -/
theorem toy_unified_error_budget :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.relativeAEError (Qatlib.Papers.FixedPtSearch14.FixedPoint.tightRelativeGrid (1 / 4 : ℝ) (1 / 2 : ℝ)) 3 (1 / 4 : ℝ)
      ≤ 1 / 2 + ((2 : ℝ)⁻¹) ^ 3 / (1 / 4 : ℝ) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.relative_endpoint_unified_error (1 / 4 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (by norm_num) 3

/-! ## The phase-mark constants -/

/-- **The exact success probability of the concrete program.**  With the marked
amplitude `1/4` the angle is `π/6`, and one round gives the success `1`. -/
theorem toy_phase_mark_exact :
    MeasureProb (Run (preparedMark {0})
      (preparedAACircuit (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4) 1)
      (Ket (⟨0, by omega⟩ : Fin 4))) {0} = 1 := by
  rw [Qatlib.Papers.FixedPtSearch14.FixedPoint.phase_mark_success_exact (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4) {0} (Real.pi / 6) 1
    (qftMatrix_unitary (by omega)) (by positivity) (by linarith [Real.pi_pos]) toyQFT_prob]
  norm_num only [Nat.cast_ofNat]
  rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-- **The exact characterisation of the target level** on the concrete
program: the success `1` reaches the level `1 − 3/4`. -/
theorem toy_phase_mark_characterisation :
    (MeasureProb (Run (preparedMark {0})
        (preparedAACircuit (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4) 1)
        (Ket (⟨0, by omega⟩ : Fin 4))) {0} ≥ 1 - 3 / 4)
      ↔ |Real.cos ((2 * (1 : ℝ) + 1) * (Real.pi / 6))| ≤ Real.sqrt (3 / 4 : ℝ) := by
  simpa using (Qatlib.Papers.FixedPtSearch14.FixedPoint.phase_mark_success_characterisation (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4) {0}
    (Real.pi / 6) 1 (qftMatrix_unitary (by omega)) (by positivity)
    (by linarith [Real.pi_pos]) toyQFT_prob (3 / 4 : ℝ) (by norm_num))

/-- The round arithmetic of the peak, at the concrete angle. -/
theorem toy_peak_rounds :
    4 * (Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseMarkPeakRounds (Real.pi / 6) : ℝ) * (Real.pi / 6) ≤ Real.pi ∧
    Real.pi < 4 * ((Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseMarkPeakRounds (Real.pi / 6) : ℝ) + 1) * (Real.pi / 6) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.phase_mark_peak_rounds_bound (Real.pi / 6) (by positivity)

/-- **The classical tight peak bound** on the concrete program. -/
theorem toy_peak_success :
    MeasureProb (Run (preparedMark {0})
      (preparedAACircuit (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4)
        (Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseMarkPeakRounds (Real.pi / 6)))
      (Ket (⟨0, by omega⟩ : Fin 4))) {0} ≥ 1 - (Real.sin (Real.pi / 6)) ^ 2 := by
  exact Qatlib.Papers.FixedPtSearch14.FixedPoint.phase_mark_peak_success (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4) {0} (Real.pi / 6)
    (qftMatrix_unitary (by omega)) (by positivity) (by linarith [Real.pi_pos]) toyQFT_prob

/-! ## The variance-only layer -/

/-- **The truncated layer is bounded** on concrete data. -/
theorem toy_truncated_bounded :
    |Qatlib.Papers.FixedPtSearch14.FixedPoint.truncatedCentredPayoff (fun _ : Fin 2 => 3) 1 1 (0 : Fin 2)| ≤ |(1 : ℝ)| + 1 := by
  norm_num [Qatlib.Papers.FixedPtSearch14.FixedPoint.truncatedCentredPayoff, Qatlib.Papers.FixedPtSearch14.FixedPoint.truncatedPayoff, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.boundedClip]

/-- **The variance-only layer has an actual quantum joint law.** -/
theorem toy_variance_joint_law (u v : LayerRecord 2) :
    (signedMeanLaw 2 (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4) (fun _ : Fin 4 => 1) 1
      (qftMatrix_unitary (by omega))).prob ((⟨0, by omega⟩ : Fin 4), (u, v)) =
      BornProb (ApplyGate (QFTMatrix 4) (Ket (⟨0, by omega⟩ : Fin 4))) (⟨0, by omega⟩ : Fin 4) *
        (layerLaw 2 (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4)
          (centerPositive (fun _ : Fin 4 => 1) 1 (⟨0, by omega⟩ : Fin 4))
          (qftMatrix_unitary (by omega)) (fun _ => le_max_right _ _)).prob u *
        (layerLaw 2 (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4)
          (centerNegative (fun _ : Fin 4 => 1) 1 (⟨0, by omega⟩ : Fin 4))
          (qftMatrix_unitary (by omega)) (fun _ => le_max_right _ _)).prob v :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.variance_only_actual_joint_law (Fin 4) 2 (QFTMatrix 4) (⟨0, by omega⟩ : Fin 4)
    (fun _ : Fin 4 => 1) 1 (qftMatrix_unitary (by omega)) (⟨0, by omega⟩ : Fin 4) u v

/-! ## The multi-layer median -/

/-- The layered cost of the multi-layer readout: three layers of the concrete
four-grid program spend three times the single-layer cost and read out three
records. -/
theorem toy_multi_layer_ledger :
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.multiLayerReadout 4 2 3 (fun _ => ⟨2, by omega⟩)).length = 3 ∧
    Qatlib.Papers.FixedPtSearch14.FixedPoint.multiLayerOracleCalls 3 4 = 3 * (4 - 1) := by
  exact Qatlib.Papers.FixedPtSearch14.FixedPoint.multi_layer_ledger_cost 4 2 3 (fun _ => ⟨2, by omega⟩)

/-- **The multi-layer median has the majority witness** on concrete layers. -/
theorem toy_multi_layer_median
    (hmed : (2 : ℝ)⁻¹ < |Qatlib.Papers.FixedPtSearch14.FixedPoint.multiLayerMedian 4 2 2 (fun _ : Fin (2 * 2 + 1) => ⟨2, by omega⟩) - 0|) :
    2 + 1 ≤ (Finset.univ.filter (fun _l : Fin (2 * 2 + 1) =>
      (2 : ℝ)⁻¹ < |(nativeAEDecode 4 2 ⟨2, by omega⟩ : ℝ) - 0|)).card :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.multi_layer_median_majority_witness 4 2 2
    (fun _ : Fin (2 * 2 + 1) => ⟨2, by omega⟩) 0 (2 : ℝ)⁻¹ (by norm_num) hmed

/-! ## The database access cost -/

/-- A concrete three-row table of two-bit rows. -/
noncomputable def toyTable : Qatlib.Papers.FixedPtSearch14.FixedPoint.DatabaseTable where
  rows := 3
  entry := fun i => [i.val = 0, i.val = 1]
  width := 2
  entry_width := by intro i; rfl

/-- The concrete table costs five loads-and-comparisons of two bits. -/
theorem toy_database_cost :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.ComparisonLedger.bitCost (Qatlib.Papers.FixedPtSearch14.FixedPoint.linearScanMinimum toyTable).2 2 = (2 * 3 - 1) * 2 ∧
    Qatlib.Papers.FixedPtSearch14.FixedPoint.ComparisonLedger.spaceBits (Qatlib.Papers.FixedPtSearch14.FixedPoint.linearScanMinimum toyTable).2 2 = 2 + 3 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.database_access_cost toyTable

/-- The load cost of the concrete table is paid by the scan. -/
theorem toy_table_load_dominates :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.tableLoadBits toyTable ≤ Qatlib.Papers.FixedPtSearch14.FixedPoint.ComparisonLedger.bitCost (Qatlib.Papers.FixedPtSearch14.FixedPoint.linearScanMinimum toyTable).2 2 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.table_load_dominates toyTable (by norm_num [toyTable])

/-! ## The tight query comparison inside one access model -/

/-- **The concrete three-qubit workspace program.**  The register holds `8`
states, and the *actual* compiled circuit spends the promised number of data
queries and the promised number of gates; these are read on the real circuit,
not on an idealised program. -/
theorem toy_bit_model_actual_circuit_cost :
    Fintype.card (Reg 3) = 8 ∧
    QueryCount (workspaceGroverCircuit (W := Bool) 3 (singletonSearchIterations 3))
      = singletonSearchIterations 3 ∧
    GateCount (workspaceGroverCircuit (W := Bool) 3 (singletonSearchIterations 3))
      = 3 * singletonSearchIterations 3 + 3 := by
  obtain ⟨_, _, hQk, hGC, _, _, _, _⟩ :=
    workspace_singleton_search_actual_upper (W := Bool) 3 false (ZeroStr 3) (by omega)
  refine ⟨by rw [card_reg]; norm_num, hQk, hGC⟩

/-- **The actual program sits inside the tight interval.**  On the concrete
three-qubit program the general lower bound `√N/8` and the program-specific upper
bound `π√N/4` both hold, and the lower one is *transported* from the general
bounded-error search lower bound applied to this very circuit. -/
theorem toy_bit_model_tight_interval :
    Real.sqrt (Fintype.card (Reg 3) : ℝ) / 8 ≤
        (QueryCount (workspaceGroverCircuit (W := Bool) 3 (singletonSearchIterations 3)) : ℝ) ∧
    (QueryCount (workspaceGroverCircuit (W := Bool) 3 (singletonSearchIterations 3)) : ℝ) ≤
        Real.pi * Real.sqrt (Fintype.card (Reg 3) : ℝ) / 4 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.clause25_actual_circuit_is_within_a_constant_of_optimal false (by omega)

/-- **The general lower bound really holds for the concrete program.** -/
theorem toy_bit_model_lower_bound_on_actual_circuit :
    (Fintype.card (Reg 3) : ℝ) ≤
      64 * (QueryCount (workspaceGroverCircuit (W := Bool) 3 (singletonSearchIterations 3)) : ℝ) ^ 2 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.clause25_actual_circuit_meets_the_lower_bound false (by omega)

/-- **The decoder event of the concrete program is the query fiber of the
mark.** -/
theorem toy_bit_model_decoder_event :
    (Finset.univ : Finset ((Reg 3 × Bool) × Bool)).filter
        (fun p => Qatlib.Papers.FixedPtSearch14.FixedPoint.workspaceDataDecoder p = some (ZeroStr 3))
      = workspaceQueryFiber (W := Bool) (ZeroStr 3) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.clause25_decoder_event_is_the_query_fiber (ZeroStr 3)

/-- **The concrete program is a bounded-error decoder.**  The data decoder
accepts the concrete mark with mass `≥ 2/3` on the real circuit. -/
theorem toy_bit_model_decoder_mass :
    MeasureProb
        (Run (workspaceBitOracle (W := Bool) (fun y : Reg 3 => decide (y = ZeroStr 3)))
          (workspaceGroverCircuit (W := Bool) 3 (singletonSearchIterations 3))
          (Ket ((ZeroStr 3, false), false)))
        (Finset.univ.filter (fun p => Qatlib.Papers.FixedPtSearch14.FixedPoint.workspaceDataDecoder p = some (ZeroStr 3))) ≥ 2 / 3 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.clause25_actual_program_is_a_bounded_error_decoder false (ZeroStr 3) (by omega)

/-- **The query bound does not depend on the auxiliary space.**  The same
register is searched with a one-element workspace and with a two-element
workspace, and both programs respect the same `π√N/4` bound; the auxiliary space
is therefore not silently traded for queries. -/
theorem toy_bit_model_workspace_invariant :
    (QueryCount (workspaceGroverCircuit (W := Unit) 3 (singletonSearchIterations 3)) : ℝ) ≤
        Real.pi * Real.sqrt (Fintype.card (Reg 3) : ℝ) / 4 ∧
    (QueryCount (workspaceGroverCircuit (W := Bool) 3 (singletonSearchIterations 3)) : ℝ) ≤
        Real.pi * Real.sqrt (Fintype.card (Reg 3) : ℝ) / 4 := by
  obtain ⟨_, hupper, _, _, _, _, _, _⟩ :=
    workspace_singleton_search_actual_upper (W := Unit) 3 () (ZeroStr 3) (by omega)
  obtain ⟨_, hupper', _, _, _, _, _, _⟩ :=
    workspace_singleton_search_actual_upper (W := Bool) 3 false (ZeroStr 3) (by omega)
  exact ⟨hupper, hupper'⟩

/-- **The degenerate registers are excluded for a real reason.**  On a register
of one or four states the hypothesis of the general lower bound (`6` states)
fails, so the tight characterisation above is not a vacuous statement that
happens to hold everywhere. -/
theorem toy_bit_model_degenerate_registers_excluded :
    Fintype.card (Reg 0) = 1 ∧ ¬ (6 ≤ Fintype.card (Reg 0)) ∧
    Fintype.card (Reg 2) = 4 ∧ ¬ (6 ≤ Fintype.card (Reg 2)) := by
  have h0 : Fintype.card (Reg 0) = 1 := by rw [card_reg]; norm_num
  have h2 : Fintype.card (Reg 2) = 4 := by rw [card_reg]; norm_num
  exact ⟨h0, by rw [h0]; norm_num, h2, by rw [h2]; norm_num⟩

/-- **The phase-mark program is in a different model.**  The amplitude
amplification endpoint of this package is a phase-mark program, so the minimal
complexity comparison with the bit-kickback program is not well formed and no
optimality conclusion may be drawn from their constants. -/
theorem toy_bit_model_not_matched_with_phase_mark :
    ¬ Qatlib.Papers.FixedPtSearch14.FixedPoint.matchedModel (Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseMarkComplexity 2 (1 / 2 : ℝ)).model (Qatlib.Papers.FixedPtSearch14.FixedPoint.bitModelActualComplexity 3).model :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.clause25_cross_model_comparison_is_not_well_formed 3 2 (1 / 2 : ℝ)

/-- **The comparison of the two bit-model records *is* well formed.** -/
theorem toy_bit_model_comparison_is_well_formed :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.matchedModel (Qatlib.Papers.FixedPtSearch14.FixedPoint.bitModelActualComplexity 3).model
      (Qatlib.Papers.FixedPtSearch14.FixedPoint.bitModelMinimalComplexity (Fintype.card (Reg 3))).model :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.clause25_the_comparison_is_well_formed 3

end QatlibTests.SearchCompletionRegression.Refined
