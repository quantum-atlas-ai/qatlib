/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionRefinedDefs
public import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.KnownFrameLocalSynthesis
public import Qatlib.Concepts.CoherentSim.CoherentOAA.ScaleEightCoherentAmplification
public import Qatlib.Concepts.RandCompile.ChannelBudget.CoherentSimulation
public import Qatlib.Papers.QLinearODE17.EndToEnd.LinearDifferentialConstruction
public import Qatlib.Papers.QLinearODE17.EndToEnd.LinearDifferentialEquations
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.CoherentTaylor
public meta import Qatlib.Papers.FixedPtSearch14.FixedPoint.CoherentTaylor
public import Qatlib.Concepts.QspSimulation.JacobiAnger.JacobiAngerCorrectedDegreeLowc
public import Qatlib.Concepts.RiskEstimation.PopulationGap.SimTaylorDefs

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Papers.FixedPtSearch14.FixedPoint
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.JacobiAnger
open Qatlib.Papers.QLinearODE17.TaylorAnalysis Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.RiskEstimation.PopulationGap
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.FactorialTaylor Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.CoherentSim.TaylorBounds
open Qatlib.Concepts.CoherentSim.TaylorEncoding
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FixedPoint
open Qatlib.Papers.QLinearODE17.EndToEnd
open Qatlib.Concepts.RandCompile.ChannelBudget

/-!
# Strict regression for the coherent simulation / linear ODE construction

This file is a strict anchor.  It imports *both* formal implementations
(the Foundations implementation and the Papers implementation), each of which
imports its own model module, and it consumes the actual constructions on
concrete inputs:

* the arbitrary-scale amplification on the concrete scale eight / three level
  pair and on the scale two / one level pair;
* the success-conditioning counterexample on the concrete two-level leakage
  model, including the twice scaled input;
* the OAA distortion on the concrete one-dimensional unitary;
* the position/value access of a concrete sparse oracle;
* the Section 7 closed-form padding choice and the Eq. (112) cutoff;
* the finite digit backend on a concrete dyadic number;
* the small-`k` counterexample of the printed Theorem 7.
-/
set_option autoImplicit false

namespace QatlibTests.CoherentSimulationCompletionRegression

open Matrix
open scoped Classical Matrix.Norms.L2Operator BigOperators
open SignalProcessing

/-- A concrete two-by-two sparse oracle with a single nonzero entry per row. -/
def demoOracle : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  if i = 0 then (if j = 0 then 3 else 0) else (if j = 1 then 4 else 0)

/-- The arbitrary-scale amplification angle lands on `π/2` after `k`
tripling steps, for the concrete scale eight / three level pair. -/
example : (3 : ℝ) ^ 3 * generalScaleAngle 3 = Real.pi / 2 := by
  exact generalScaleAngle_tripling 3

/-- The charged attenuation macro of the concrete scale eight / three level
pair carries the intended entry. -/
example : generalScaleAttenuation 8 3 false false =
    (8 * Real.sin (generalScaleAngle 3) : ℂ) := by
  exact generalScaleAttenuation_entry 8 3

/-- The scale eight / three level pair is admissible. -/
example : generalScaleAdmissible 8 3 := by
  have hb := scaleEight_parameter_bounds
  refine ⟨by norm_num, ?_⟩
  rw [show generalScaleAngle 3 = Real.pi / 54 by norm_num [generalScaleAngle]]
  exact hb.2

/-- The success-conditioned state of the twice scaled success state is the
success state itself: the conditioning is not homogeneous of degree one. -/
example : normalizedSuccessBranch demoLeakProjector (2 • demoSuccessState)
    = demoSuccessState := by
  exact normalizedSuccessBranch_scaled

/-- The success-conditioned map sends `ψ` and `2·ψ` to the same state. -/
example : normalizedSuccessBranch demoLeakProjector (2 • demoSuccessState)
    = normalizedSuccessBranch demoLeakProjector demoSuccessState := by
  rw [normalizedSuccessBranch_scaled, normalizedSuccessBranch_success]

/-- The twice scaled success state is not the success state, so the
success-conditioned map is not the action of a gate. -/
example : (2 • demoSuccessState) ≠ demoSuccessState := by
  intro h
  have hfalse := congrFun h false
  simp [demoSuccessState] at hfalse

/-- The row mass of the concrete sparse oracle is carried by its
positions. -/
example : sparseRowMass demoOracle 0 = 3 := by
  simp [sparseRowMass, demoOracle]

/-- The column mass of the concrete sparse oracle is carried by its
positions as well. -/
example : sparseColumnMass demoOracle 1 = 4 := by
  simp [sparseColumnMass, demoOracle]

/-- The closed form of the paper's inverse cutoff. -/
example : explicitInverseCutoff 2 3 = 2 * 2 * (1 + 2 + 3) := by
  exact eq112_cutoff_closed_form 2 1

/-- The labelled workspace and the step count of the closed-form choice. -/
example : section7LabelCount { p := 3, m := 2, k := 4, kq := 5 } = 2 * 5 + 3 + 1 ∧
    section7StepCount { p := 3, m := 2, k := 4, kq := 5 } = 2 * 5 := by
  exact ⟨rfl, rfl⟩

/-- The finite digit backend rounds the concrete dyadic number exactly. -/
example : (roundFiniteDigit (1 / 2) 4).value = 1 / 2 := by
  norm_num [roundFiniteDigit, FiniteDigit.value]

/-- The finite digit backend carries `bits+1` classical bits and `bits`
quantum rotations. -/
example : finiteDigitBitCount (roundFiniteDigit (1 / 2) 4) = 5 ∧
    finiteDigitGateCount (roundFiniteDigit (1 / 2) 4) = 4 := by
  exact finiteDigit_counts (1 / 2) 4

/-- The printed constant of Theorem 7 fails at the concrete small order
`k = 3`. -/
example : ‖taylorTransPoly 3 2 (Complex.I : ℂ)‖ > frozenUniformConstant := by
  exact frozenUniformConstant_fails_at_three

end QatlibTests.CoherentSimulationCompletionRegression


/-! # Strict regression for the end-to-end linear differential equation
construction -/

namespace QatlibTests.LinearDifferentialEquationExecutionRegression


/-- The source access ledger charges `(m+1)·ρ` controlled preparations. -/
example : ∀ m ρ bits workspace : ℕ,
    (sourceAccessLedger m ρ bits workspace).controlledPreparations = (m + 1) * ρ :=
  fun m ρ bits workspace => (Qatlib.Papers.QLinearODE17.EndToEnd.clause18_source_access_ledger m ρ bits workspace).1

/-- The concrete ledger at `m = 3`, `ρ = 2`. -/
example : (sourceAccessLedger 3 2 0 0).controlledPreparations = 8 := by
  exact (Qatlib.Papers.QLinearODE17.EndToEnd.clause18_source_access_ledger 3 2 0 0).1

/-- The per-run query count of the source program charges the published
Theorem 9 inverse access. -/
example : ∀ pars : Section7Parameters, ∀ s nq : ℕ,
    2 * nq - 1 ≤ eq112QueryCount pars s nq :=
  Qatlib.Papers.QLinearODE17.EndToEnd.clause19_query_count_charges_inverse

/-- The finite digit backend counts. -/
example : ∀ x : ℝ, ∀ bits : ℕ,
    finiteDigitBitCount (roundFiniteDigit x bits) = bits + 1 ∧
      finiteDigitGateCount (roundFiniteDigit x bits) = bits :=
  Qatlib.Papers.QLinearODE17.EndToEnd.clause20_finite_digit_backend_counts

/-- The small-`k` uniform constant of the source Theorem 7. -/
example : ∀ k b : ℕ,
    (Nat.factorial b : ℝ) / (Nat.factorial (k + 1) : ℝ) ≤ (Nat.factorial b : ℝ) :=
  Qatlib.Papers.QLinearODE17.EndToEnd.clause21_small_order_uniform

/-! ## The numerical content of the finite-digit backend -/

/-- The dyadic rounding of `x` to `bits` fractional digits never exceeds the
magnitude of its input: the source backend rounds *down*. -/
example : ∀ x : ℝ, ∀ bits : ℕ, dyadicMagnitude x bits ≤ |x| :=
  Qatlib.Papers.QLinearODE17.EndToEnd.clause20_dyadic_magnitude_le

/-- The dyadic rounding loses strictly less than `2^{-bits}`: the actual error
budget of the source finite-digit backend. -/
example : ∀ x : ℝ, ∀ bits : ℕ,
    |x| - dyadicMagnitude x bits < finiteDigitErrorBudget bits :=
  Qatlib.Papers.QLinearODE17.EndToEnd.clause20_dyadic_error_bound

/-- The concrete error bound at `bits = 3` for a non-trivial input. -/
example : |(7 / 3 : ℝ)| - dyadicMagnitude (7 / 3) 3 < finiteDigitErrorBudget 3 :=
  Qatlib.Papers.QLinearODE17.EndToEnd.clause20_dyadic_error_bound (7 / 3) 3

/-- The rounded datum carries exactly the dyadic magnitude of `x`, up to its
sign. -/
example : ∀ x : ℝ, ∀ bits : ℕ,
    |(roundFiniteDigit x bits).value| = dyadicMagnitude x bits :=
  Qatlib.Papers.QLinearODE17.EndToEnd.clause20_finite_digit_value_abs

/-- The signed error of the finite-digit backend is strictly less than
`2^{-bits}`. -/
example : ∀ x : ℝ, ∀ bits : ℕ,
    |x - (roundFiniteDigit x bits).value| < finiteDigitErrorBudget bits :=
  Qatlib.Papers.QLinearODE17.EndToEnd.clause20_finite_digit_signed_error

/-- The concrete signed error at `bits = 3` for a negative input. -/
example : |(-7 / 3 : ℝ) - (roundFiniteDigit (-7 / 3) 3).value|
    < finiteDigitErrorBudget 3 :=
  Qatlib.Papers.QLinearODE17.EndToEnd.clause20_finite_digit_signed_error (-7 / 3) 3

/-! The whole end-to-end endpoint is axiom-clean. -/
#print axioms clause18_endpoint
#print axioms clause19_endpoint
#print axioms clause20_endpoint
#print axioms clause21_endpoint

end QatlibTests.LinearDifferentialEquationExecutionRegression

/-! ## Strict consumers and additional constructions for the coherent Taylor simulation -/

namespace QatlibTests.CoherentTaylorExecution

open Matrix Encoding SignalProcessing
open scoped Classical BigOperators Matrix.Norms.L2Operator

-- The zeroth order, the two endpoints, and the fixed segment count all invoke the actual infinite-series theorems.
example : (∑' j : ℕ, (0 : ℝ) ^ (0 + 1 + j) / ((0 + 1 + j).factorial : ℝ)) = 0 := by
  simp

example : Summable (fun j : ℕ => (1 : ℝ) ^ (0 + 1 + j) /
      ((0 + 1 + j).factorial : ℝ)) ∧
    (∑' j : ℕ, (1 : ℝ) ^ (0 + 1 + j) / ((0 + 1 + j).factorial : ℝ)) ≤ 2 := by
  simpa using factorialTaylor_tail 1 0 (by norm_num) (by norm_num)

example (Λ T k : ℕ) :
    let s := taylorSegments Λ T
    let K := factorialTaylorCutoff (factorialTaylorPrecision s k)
    (s : ℝ) * Real.sqrt (2 * coherentOAAError (2 / ((K + 1).factorial : ℝ))) ≤
      (1 / 2 : ℝ) ^ k :=
  factorialTaylor_coherent_precision (taylorSegments Λ T) k

example : taylorSegments 0 0 = 1 := by decide

-- Keeping the seed address, the fixed segment count, and the cutoff, the consumer covers any dimension `D`, including the zero-dimensional case.
example {J : Type} [Fintype J] [DecidableEq J]
    (D : ℕ) (h : J → ℝ) (U : J → Operator D) (j₀ : J)
    (t : ℝ) (Λ T k : ℕ)
    (hU : ∀ j, U j ∈ unitaryGroup (Fin D) ℂ ∧ (U j).IsHermitian)
    (hΛ : (∑ j, |h j|) ≤ Λ) (hT : |t| ≤ T) :
    let s := taylorSegments Λ T
    let K := logTaylorCutoff s k
    let cs := logTaylorSimulationWord (D := D) h j₀ t Λ T k
    WellFormedAdjointCircuit cs ∧
      adjointQueryCount cs = 3 * s * K ∧ adjointGateCount cs = s * (6 * K + 13) ∧
      adjointQueryCount (adjointCircuit cs) = 3 * s * K ∧
      adjointGateCount (adjointCircuit cs) = s * (6 * K + 13) ∧
      ∀ ψ : QState (Fin D),
        ‖toEuclidean_fromVec (evaluate (taylorQuery U K) cs *ᵥ (taylorFrame j₀ K *ᵥ ψ) -
          taylorFrame j₀ K *ᵥ (hamiltonianEvolution (∑ j, (h j : ℂ) • U j) t *ᵥ ψ))‖ ≤
          (1 / 2 : ℝ) ^ k * ‖toEuclidean_fromVec ψ‖ := by
  obtain ⟨hwf, hq, hg, hiq, hig⟩ :=
    log_taylor_actual_program_and_inverse_cost D h U j₀ t Λ T k hU hΛ hT
  exact ⟨hwf, hq, hg, hiq, hig,
    log_taylor_coherent_full_workspace_error D h U j₀ t Λ T k hU hΛ hT⟩

-- The full-workspace error and the forward/inverse costs belong directly to the same factorialTaylorWord.
example {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (h : J → ℝ) (U : J → Matrix I I ℂ) (j₀ : J) (t : ℝ) (Λ T k : ℕ)
    (hU : ∀ j, U j ∈ unitaryGroup I ℂ ∧ (U j).IsHermitian)
    (hΛ : (∑ j, |h j|) ≤ Λ) (hT : |t| ≤ T) :
    let s := taylorSegments Λ T
    let K := factorialTaylorCutoff (factorialTaylorPrecision s k)
    let cs := factorialTaylorWord (I := I) h j₀ t Λ T k
    WellFormedAdjointCircuit cs ∧
      adjointQueryCount cs = 3 * s * K ∧ adjointGateCount cs = s * (6 * K + 13) ∧
      adjointQueryCount (adjointCircuit cs) = 3 * s * K ∧
      adjointGateCount (adjointCircuit cs) = s * (6 * K + 13) ∧
      ∀ ψ : QState I,
        ‖toEuclidean_fromVec (evaluate (taylorQuery U K) cs *ᵥ (taylorFrame j₀ K *ᵥ ψ) -
          taylorFrame j₀ K *ᵥ (hamiltonianEvolution (∑ j, (h j : ℂ) • U j) t *ᵥ ψ))‖ ≤
          (1 / 2 : ℝ) ^ k * ‖toEuclidean_fromVec ψ‖ := by
  exact factorial_taylor_actual_simulation_and_paid_inverse J I h U j₀ t Λ T k hU hΛ hT

-- The admissible level count is no longer paid for externally; pick a scale that is neither `2` nor `8`.
example : generalScaleAdmissible (7 / 3) (Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedScaleLevels 3) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedScaleLevels_admissible (7 / 3) 3 (by norm_num) (by norm_num)

example : generalScaleAdmissible 0 (Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedScaleLevels 0) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedScaleLevels_admissible 0 0 (by norm_num) (by norm_num)

example (bound : ℕ) : 3 ^ Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedScaleLevels bound ≤ 6 * bound + 3 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedScale_degree_le bound

example (θ : ℝ) (bits : ℕ) :
    |Real.cos θ - Real.cos (quantizedReal θ bits)| < (1 / 2 : ℝ) ^ bits :=
  (Qatlib.Papers.FixedPtSearch14.FixedPoint.quantizedReal_trig_error θ bits).2

example : |(-7 / 3 : ℝ) - quantizedReal (-7 / 3) 4| < (1 / 2 : ℝ) ^ 4 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.quantizedReal_error (-7 / 3) 4

-- An explicit upper bound is supplemented for the actual corrected Jacobi–Anger selector, and the existing tail error bound is retained.
theorem jacobiAnger_degree_upper_and_tail (τ ε : ℝ)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let q := Qatlib.Concepts.QsvtCore.PhaseExistence.lcCorrectedQ τ ε
    (q : ℝ) ≤ max (3 * τ + 2)
      (max 4 (3 * Real.log (32 / ε) /
        Real.log (1 + Real.log (32 / ε) / max τ 1) + 2)) ∧
      4 * τ ^ (q : ℝ) / (2 ^ (q : ℝ) * (q.factorial : ℝ)) ≤ ε / 8 := by
  have hL : 0 < Real.log (32 / ε) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hε]
    linarith
  have hm : 0 < max τ 1 := lt_of_lt_of_le (by norm_num) (le_max_right τ 1)
  have hd : 0 < Real.log (1 + Real.log (32 / ε) / max τ 1) := by
    apply Real.log_pos
    have hp := div_pos hL hm
    linarith
  refine ⟨Qatlib.Papers.FixedPtSearch14.FixedPoint.max_natCeil_degree_upper _ _ (by positivity) (by positivity), ?_⟩
  exact (Qatlib.Concepts.QspSimulation.JacobiAnger.jacobiAngerCorrectedDegree τ ε hτ hε hε1).1

-- The actual carry, multiplication, and factorial: the executed results and the resources are all reducible.
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.binaryValue (Qatlib.Papers.FixedPtSearch14.FixedPoint.binaryAdd [true, true] [true] false).bits = 4 := by decide +kernel
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.binaryValue (Qatlib.Papers.FixedPtSearch14.FixedPoint.binaryMultiply [true, true] [true, false, true]).bits = 15 := by
  decide +kernel
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.binaryValue (Qatlib.Papers.FixedPtSearch14.FixedPoint.binaryFactorial 5).bits = 120 := by decide +kernel
example : (Qatlib.Papers.FixedPtSearch14.FixedPoint.binaryFactorial 5).booleanOps ≤ 28 * 5 * 6 ^ 3 :=
  (Qatlib.Papers.FixedPtSearch14.FixedPoint.binaryFactorial_correct 5).2.2

-- Run the finite fiber enumeration; independently check the actual multiplicities of the word with mixed times and of the word repeating a single time.
#eval show IO Unit from do
  unless Qatlib.Papers.FixedPtSearch14.FixedPoint.gridWordMultiplicity 2 2 [0, 1] == 2 do
    throw (IO.userError "混合时刻的实际纤维重数应为 2")
  unless Qatlib.Papers.FixedPtSearch14.FixedPoint.gridWordMultiplicity 2 2 [0, 0] == 1 do
    throw (IO.userError "相同时刻的实际纤维重数应为 1")

example {I : Type} [Fintype I] [DecidableEq I] (H : Fin 2 → Matrix I I ℂ) (τ : ℝ) :
    (∑ l ∈ Finset.range (3 + 1),
      ((-Complex.I * (τ : ℂ) / 2) ^ l / (l.factorial : ℂ)) • Qatlib.Papers.FixedPtSearch14.FixedPoint.gridCube H l) =
      ∑ l ∈ Finset.range (3 + 1),
        ((-Complex.I * (τ : ℂ) / 2) ^ l / (l.factorial : ℂ)) • Qatlib.Papers.FixedPtSearch14.FixedPoint.canonicalGridCube H l :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.taylor_gridCube_transport H τ 3

example (l M : ℕ) :
    (∑ word ∈ Finset.univ.image (fun times : Fin l → Fin M => Qatlib.Papers.FixedPtSearch14.FixedPoint.orderedGridTimes times),
      Qatlib.Papers.FixedPtSearch14.FixedPoint.gridWordMultiplicity l M word) = M ^ l := Qatlib.Papers.FixedPtSearch14.FixedPoint.gridWordMultiplicity_total l M

-- The reversible-exchange backing of the source physical reset contract; the actual circuit width is `2a` and the cost is `3a`.

theorem exchangePrefix_cat (n : ℕ) (r s : Reg n) :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.exchangePrefix n n (simCat r s) = simCat s r := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Qatlib.Papers.FixedPtSearch14.FixedPoint.exchangePrefix, Fin.val_castAdd, dite_eq_left j.isLt, ite_eq_left j.isLt]
    change simCat r s (Fin.natAdd n j) = simCat s r (Fin.castAdd n j)
    simp only [simCat, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Sum.elim_inr]
  · have hj : ¬n + j.val < n := by omega
    simp only [Qatlib.Papers.FixedPtSearch14.FixedPoint.exchangePrefix, Fin.val_natAdd, dite_eq_right hj, Nat.add_sub_cancel_left,
      ite_eq_left j.isLt]
    change simCat r s (Fin.castAdd n j) = simCat s r (Fin.natAdd n j)
    simp only [simCat, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Sum.elim_inr]

theorem simPad_self (n : ℕ) (r : Reg n) : simPad n n r = r := by
  funext i
  simp [simPad, i.isLt]

theorem physical_reset_word_consumer (a : ℕ) : HasPhysicalResetDiscard a := by
  obtain ⟨hl, hlen, hrun⟩ := Qatlib.Papers.FixedPtSearch14.FixedPoint.exchangeWord_correct a a le_rfl
  refine ⟨a + a, Qatlib.Papers.FixedPtSearch14.FixedPoint.exchangeWord a a, hl, le_rfl, by omega, ?_⟩
  intro r
  rw [simPad_self, simPad_self, hrun, exchangePrefix_cat]

-- Regression for the historical counterexample to the fixed-gate backend: the counterexample is retained as a negative result and is not counted as a new capability.
theorem no_fixed_gate_backend : ¬Qatlib.Concepts.RiskEstimation.PopulationGap.HasFixedGateBackend := by
  rintro ⟨C, hC⟩
  have hU : (-1 : Matrix (Reg 0) (Reg 0) ℂ) ∈ Matrix.unitaryGroup (Reg 0) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp
  obtain ⟨gs, hlegal, _, houtput⟩ := hC 0 (-1) hU (1 / 2) (by norm_num)
  have hgs := (Qatlib.Papers.FixedPtSearch14.FixedPoint.zeroWire_legal_iff gs).mp hlegal
  subst gs
  let r : Reg 0 := fun i => i.elim0
  obtain ⟨φ, hrun, herr⟩ := houtput r
  have he : φ = Ket r := by
    simpa [finiteWordRun, finiteWordLegal, finiteCodeCircuit, Run] using hrun.symm
  rw [he] at herr
  have hket (i : Reg 0) : Qatlib.Foundations.PureStateMath.Ket r i = 1 := by
    simp [Qatlib.Foundations.PureStateMath.Ket, Subsingleton.elim i r]
  norm_num [Matrix.neg_mulVec, hket] at herr

#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.exchangeWord_correct
#print axioms physical_reset_word_consumer
#print axioms no_fixed_gate_backend
#print axioms log_taylor_coherent_full_workspace_error
#print axioms log_taylor_actual_program_and_inverse_cost
#print axioms factorial_taylor_tail_and_coherent_precision
#print axioms factorial_taylor_actual_simulation_and_paid_inverse
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedScale_workspace_error_and_cost
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedScale_degree_le
#print axioms jacobiAnger_degree_upper_and_tail
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.quantizedReal_trig_error
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.binaryFactorial_correct
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.taylor_gridCube_transport

-- For an arbitrary data state embedded through the existing clean-frame embedding, the actual finite phase word runs on the ancilla bits.
theorem clean_phase_embed_consumer (n k : ℕ) (ψ : QState (Reg n)) :
    finiteWordRun (n + (n + 1)) (Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord n k) (knownFrameEmbed n ψ) =
      some (knownFrameEmbed n (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedTPhase ^ k • ψ)) := by
  rw [knownFrameEmbed_smul]
  apply Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord_run (n + (n + 1)) ⟨n, by omega⟩ k
  intro x hx
  have hwork : (regAppendEquiv n (n + 1) x).2 ≠ (fun _ => false) := by
    intro he
    have hh := congrFun he (0 : Fin (n + 1))
    rw [regAppendEquiv_apply_snd] at hh
    change x ⟨n, by omega⟩ = false at hh
    rw [hx] at hh
    contradiction
  rw [knownFrameEmbed_apply, ite_eq_right hwork, mul_zero]

-- The actual six-gate repair corresponding to the original zero-data-wire `-1` counterexample, with the arbitrary input scalar preserved.
example (ψ : QState (Reg 0)) :
    finiteWordRun 1 (Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord 0 4) (knownFrameEmbed 0 ψ) =
      some (knownFrameEmbed 0 (-ψ)) := by
  simpa only [Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedTPhase_four, neg_one_smul] using clean_phase_embed_consumer 0 4 ψ

-- The same actual forward/inverse word on arbitrary data and workspace widths, with a uniform 18-gate bound; the inverse is not free.
theorem clean_phase_paid_inverse_consumer (n : ℕ) (w : Fin n) (k : ℕ)
    (ψ : QState (Reg n)) :
    finiteWordLegal n (finiteWordAdjoint (Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord w.val k)) = true ∧
      finiteWordRun n (Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord w.val k ++
        finiteWordAdjoint (Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord w.val k)) ψ = some ψ ∧
      GateCount (finiteCodeCircuit n (Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord w.val k ++
        finiteWordAdjoint (Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord w.val k))) ≤ 18 := by
  obtain ⟨hl, _, _, _⟩ := Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord_resources n w k
  obtain ⟨hi, _, hrun, hcost⟩ :=
    finite_gate_word_paid_adjoint_semantics n (Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord w.val k) ψ hl
  have hboth : finiteWordLegal n (Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord w.val k ++
      finiteWordAdjoint (Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord w.val k)) = true := by
    simpa only [finiteWordLegal, List.all_append, Bool.and_eq_true] using And.intro hl hi
  refine ⟨hi, ?_, ?_⟩
  · rw [finiteWordRun, ite_eq_left hboth, hrun]
  · rw [hcost]
    simp only [Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord, Qatlib.Papers.FixedPtSearch14.FixedPoint.cleanPhaseWord, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate]
    have hm := Nat.mod_lt k (by decide : 0 < 8)
    omega

-- The four `T` gates apply a relative phase to the two correlated amplitudes; the global phase is not quotiented out here.
theorem controlled_phase_bell_consumer (a b : ℂ) :
    finiteWordRun 2 (List.replicate 4 (.t 0))
      (fun x => if x 0 then (if x 1 then b else 0) else (if x 1 then 0 else a)) =
      some (fun x => if x 0 then (if x 1 then -b else 0) else (if x 1 then 0 else a)) := by
  calc
    _ = some (fun x : Reg 2 => (if x 0 then Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedTPhase ^ 4 else 1) *
        (if x 0 then (if x 1 then b else 0) else (if x 1 then 0 else a))) :=
      Qatlib.Papers.FixedPtSearch14.FixedPoint.tWord_run 2 (0 : Fin 2) 4 _
    _ = _ := by
      rw [Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedTPhase_four]
      congr 1
      funext x
      cases x 0 <;> cases x 1 <;> simp

#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.cleanPhaseWord_run_support
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord_run
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.boundedCleanPhaseWord_resources
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.tWord_run
#print axioms clean_phase_embed_consumer
#print axioms clean_phase_paid_inverse_consumer
#print axioms controlled_phase_bell_consumer

end QatlibTests.CoherentTaylorExecution
