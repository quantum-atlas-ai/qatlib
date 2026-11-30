/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.QSingValue19.AlgorithmApps.LcuQsvtStack
public import Qatlib.Papers.QSingValue19.AlgorithmApps.LcuQsvt
public import Qatlib.Concepts.FiniteLocc.LOCCProgram.LayerStrippingCertifiedStability

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.QueryWordCore.HamiltonianQuery Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Papers.HamLCUSim12.LCUDeferred
open Qatlib.Papers.HamLCUSim12.Multiproduct
open Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.SketchSpectral.MatrixFunctions
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Concepts.QsvtCore.PhaseExistence.GslwSourceQsvt
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
open Qatlib.Concepts.FiniteLocc.LOCCProgram.LayerStrippingCertifiedStability
open Qatlib.Concepts.FiniteLocc.LOCCProgram.LayerStrippingCertifiedStability.CertLayerStrip
open Qatlib.Papers.QSingValue19.AlgorithmApps

/-!
# Strict regression for the LCU-QSVT effective-consumer construction

The same construction is exercised on a nontrivial continuous target, on the
degenerate branches (empty word, degree-one grid, interval endpoints) and on
the measured access ledger of the compiled word.
-/
set_option autoImplicit false

namespace QatlibTests.LcuQsvtRegression
open Matrix Polynomial
open SignalProcessing Encoding
open scoped BigOperators

/-- A nontrivial general continuous target on the signal interval. -/
def regTarget : ℝ → ℂ := fun x => ((x : ℝ) : ℂ)

/-- Its computable modulus of continuity. -/
def regModulus : ℝ → ℝ := fun t => t

/-- The target of the regression really has the claimed modulus. -/
theorem regModulus_is : ModulusOfContinuity regTarget regModulus := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    simp only [regModulus]
    linarith
  · simp [regModulus]
  · intro x y _hx _hy
    have hxy : regTarget x - regTarget y = (((x - y : ℝ) : ℂ)) := by
      simp only [regTarget]
      push_cast
      ring
    rw [hxy, Complex.norm_real, Real.norm_eq_abs]
    simp only [regModulus]
    exact le_rfl

/-- The Bernstein weights sum to one at a nontrivial signal. -/
theorem reg_weight_sum : ∑ k ∈ Finset.range (3 + 1), lcuBernsteinWeight 3 (1 / 2) k = 1 :=
  lcu_weight_sum 3 (1 / 2)

/-- The weights are nonnegative at the left endpoint of the signal interval. -/
theorem reg_weight_nonneg : 0 ≤ lcuBernsteinWeight 3 (-1) 0 :=
  lcu_weight_nonneg 3 (-1) 0 (by norm_num) (by norm_num)

/-- The second moment of the grid at a nontrivial signal. -/
theorem reg_weight_sq_moment :
    ∑ k ∈ Finset.range (4 + 1), lcuBernsteinWeight 4 (1 / 3) k
        * (lcuBernsteinNode 4 k - 1 / 3) ^ 2 = (1 - (1 / 3) ^ 2) / 4 :=
  lcu_weight_sq_moment 4 (1 / 3) (by norm_num)

/-- The degree-one grid averages the two endpoints, so the Bernstein
polynomial of the identity at the centre of the interval is the centre. -/
theorem reg_eval_centre : (lcuBernsteinPoly 1 regTarget).eval ((0 : ℝ) : ℂ) = 0 := by
  rw [lcu_bernstein_eval]
  simp only [Finset.sum_range_succ]
  simp [lcuBernsteinWeight, lcuBernsteinNode, regTarget]
  ring

/-- The certified error of the degree-two plan at a nontrivial scale. -/
theorem reg_error :
    ‖(lcuBernsteinPoly 2 regTarget).eval ((1 / 2 : ℝ) : ℂ) - regTarget (1 / 2)‖
      ≤ regModulus (1 / 4) + regModulus 2 / ((2 : ℝ) * (1 / 4) ^ 2) :=
  lcu_bernstein_error_le regModulus_is 2 (by norm_num) (1 / 4) (by norm_num) (1 / 2)
    ⟨by norm_num, by norm_num⟩

/-- The read-counted plan charges one target read per grid node and two
modulus reads. -/
theorem reg_plan :
    ∃ plan : LcuApproxPlan,
      plan.degree = 2 ∧ plan.evalReads = 3 ∧ plan.modulusReads = 2 ∧
        plan.error = regModulus (1 / 4) + regModulus 2 / ((2 : ℝ) * (1 / 4) ^ 2) := by
  obtain ⟨plan, hdeg, hreads, hmod, herr, _⟩ :=
    lcu_bernstein_plan regModulus_is 2 (by norm_num) (1 / 4) (by norm_num) (1 / 2)
      ⟨by norm_num, by norm_num⟩
  exact ⟨plan, hdeg, hreads, hmod, herr⟩

/-- The grid of degree `n` reads the target at exactly `n + 1` nodes. -/
theorem reg_grid_length : (lcuBernsteinGrid 4).length = 5 := by
  rw [lcuBernsteinGrid_length]

/-- The measured access quadruple of a nontrivial source word. -/
theorem reg_cpp_quadruple :
    cppCounts (cppCompile (sourceRealFamily [1 / 2, 3 / 2, 5 / 2])) = (3, 2, 4, 3) := by
  rw [lcu_cpp_quadruple]
  rfl

/-- The degenerate empty source word is charged nothing. -/
theorem reg_cpp_quadruple_empty :
    cppCounts (cppCompile (sourceRealFamily ([] : List ℝ))) = (0, 0, 0, 0) := by
  rw [lcu_cpp_quadruple]
  rfl


/-! The construction is axiom-clean and uses only the project whitelist. -/
#print axioms lcu_bernstein_error_le
#print axioms lcu_bernstein_plan
#print axioms lcu_bernstein_eval
#print axioms lcu_weight_sq_moment
#print axioms lcu_application_chain
#print axioms lcu_cpp_quadruple
#print axioms lcu_degreeZero_range
#print axioms lcu_degreeZero_transform_sharp


/-- The degree-zero response range of the source convention: the empty table
realises the unit constant one, the two-angle table realises every unit
constant, and a constant different from one needs at least two angles. -/
theorem reg_degree_zero_range :
    (sourcePhaseResponse ([] : List ℝ) = Polynomial.C (1 : ℂ)) ∧
    (sourcePhaseResponse [Complex.arg (1 : ℂ), 0] = Polynomial.C (1 : ℂ)) ∧
    (sourcePhaseResponse [Complex.arg Complex.I, 0] = Polynomial.C Complex.I) ∧
    (∀ Ψ : List ℝ, sourcePhaseResponse Ψ = Polynomial.C Complex.I → 2 ≤ Ψ.length) := by
  refine ⟨sourcePhaseResponse_nil, ?_, ?_, ?_⟩
  · exact sourcePhaseResponse_arg_pair (1 : ℂ) (by norm_num [Complex.normSq])
  · exact sourcePhaseResponse_arg_pair Complex.I (by norm_num [Complex.normSq])
  · intro Ψ hΨ
    exact length_two_le_of_sourcePhaseResponse_const hΨ (by norm_num [Complex.normSq]) (by intro h; have h1 := congrArg Complex.re h; simp at h1)

/-- The packaged degree-zero range classification. -/
theorem reg_lcu_degree_zero_range :
    (Complex.I = 1 ∨ sourcePhaseResponse [Complex.arg Complex.I, 0] = Polynomial.C Complex.I) ∧
    (Complex.I ≠ 1 →
      sourcePhaseResponse [Complex.arg Complex.I, 0] = Polynomial.C Complex.I ∧
      (∀ Ψ : List ℝ, sourcePhaseResponse Ψ = Polynomial.C Complex.I → 2 ≤ Ψ.length) ∧
      (∀ Ψ : List ℝ, sourcePhaseResponse Ψ = Polynomial.C Complex.I → Ψ.length % 2 = 0)) :=
  lcu_degreeZero_range Complex.I (by norm_num [Complex.normSq])

/-! ## The response-to-word conversion and the Cor10 solver -/

/-- A concrete source `Th3` pair: the degree-zero pair with unit constant. -/
theorem regTh3Pair : CompletedPair 0 (Polynomial.C (1 : ℂ)) (0 : Polynomial ℂ) where
  degreeP := by simp
  degreeQ := by simp
  parityP := by simp [HasResponseParity]
  parityQ := by simp [HasResponseParity]
  normalization := by
    simp [responsePairNorm]

/-- The real angle table of a phase list recovers the phase list. -/
theorem reg_source_table_recovery :
    (([Complex.I, -1] : List ℂ).map Complex.arg).map anglePhase = [Complex.I, -1] := by
  refine lcu_source_table_recovery ?_
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact isPhase_of_normSq (by norm_num [Complex.normSq])
  · exact isPhase_of_normSq (by norm_num [Complex.normSq])

/-- The printed equation (4) step is the forward response step with the
residual component sign-flipped. -/
theorem reg_eq3_step :
    lcuEq3Step Complex.I (Polynomial.C (1 : ℂ), Polynomial.C Complex.I)
      = lcuResponseStep Complex.I (Polynomial.C (1 : ℂ), -Polynomial.C Complex.I) :=
  lcu_eq3_step_eq Complex.I (Polynomial.C (1 : ℂ), Polynomial.C Complex.I)

/-- The printed equation (4) pair carries the response parity of the forward
response pair, so the two conventions share one degree/parity contract. -/
theorem reg_eq3_parity :
    (lqEq3Pair (1 : ℂ) [Complex.I, -1]).1.eval (-(3 / 10 : ℂ))
        = (-1 : ℂ) ^ 2 * (lqEq3Pair (1 : ℂ) [Complex.I, -1]).1.eval (3 / 10 : ℂ) ∧
      (lqEq3Pair (1 : ℂ) [Complex.I, -1]).2.eval (-(3 / 10 : ℂ))
        = -((-1 : ℂ) ^ 2) * (lqEq3Pair (1 : ℂ) [Complex.I, -1]).2.eval (3 / 10 : ℂ) :=
  lcu_eq3_parity (1 : ℂ) [Complex.I, -1] (3 / 10 : ℂ)

/-- The concrete equation (3) word parameters of a source table. -/
theorem reg_eq3_word_parameters :
    ∃ z0 : ℂ, ∃ zs : List ℂ,
      z0 = anglePhase (([1] : List ℝ).headI) ∧
      zs = (([1] : List ℝ)).tail.map anglePhase ∧
      (([1] : List ℝ)).map anglePhase = z0 :: zs ∧
      zs.length + 1 = ([1] : List ℝ).length ∧
      lqEq3Pair z0 zs = lqEq3Pair (anglePhase (([1] : List ℝ).headI)) (([1] : List ℝ).tail.map anglePhase) :=
  lcu_eq3_word_parameters (Φ := ([1] : List ℝ)) (by simp)

/-- The Cor10-caliber solver returns a concrete table, the exact query count and
the global-phase conversion equality to the source convention. -/
theorem reg_cor10_solver :
    ∃ s : LcuSynthesizedPair,
      s.phases.length = 0 ∧
      s.table.length = 0 ∧
      s.table.map anglePhase = s.phases ∧
      IsPhase s.base ∧
      responseP s.base s.phases = Polynomial.C (1 : ℂ) ∧
      responseQ s.base s.phases = 0 ∧
      sourcePhaseResponse s.table = Polynomial.C (star s.base) * Polynomial.C (1 : ℂ) ∧
      responseQ 1 (s.table.map anglePhase) = Polynomial.C (star s.base) * 0 ∧
      s.cost ≤ lqSynthOpCount 0 := by
  obtain ⟨s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    lcu_cor10_solver (n := 0) (P := Polynomial.C (1 : ℂ)) (Q := 0) regTh3Pair
  exact ⟨s, h1, h2, h3, h4, h6, h7, h8, h9, h10⟩

/-! The construction is axiom-clean and uses only the project whitelist. -/
#print axioms lcu_cor10_solver
#print axioms lcu_eq3_step_eq
#print axioms lcu_eq3_parity
#print axioms lcu_eq3_word_parameters
#print axioms lcu_source_table_recovery

/-! ## The machine cost ledger of the same execution -/


/-- The machine-level cost ledger of a nontrivial run: the adjoint data
queries, the fixed phase gates, the Pauli atoms with their time-varying clock,
the integer bit-time of the classical work and the reset-and-discard charge
are all extracted from the same dynamic resource word. -/
theorem reg_machine_ledger :
    let a := Qatlib.Concepts.ResourceBounds.AsymBounds.ResourceBoundsDefs.account 1 (lcuMachineWord 3 2 5 7)
    a.queries = 0 ∧
    a.adjointQueries = 3 ∧
    a.hamiltonianCount = 2 ∧
    a.hamiltonianTicks = 2 * 5 ∧
    a.macroGates = 3 + 1 ∧
    a.basicGates = 3 + 1 ∧
    a.depth = 2 * 3 + 2 + 5 ∧
    a.classicalBits = 7 + 8 := by
  exact lcu_machine_ledger 3 2 5 7

/-! The machine ledger is axiom-clean and uses only the project whitelist. -/
#print axioms lcu_machine_ledger

end QatlibTests.LcuQsvtRegression
/-! # Certified construction endpoints exercised on concrete instances. -/

namespace QatlibTests.LcuQsvtExecutionRegression

set_option maxHeartbeats 4000000

open SignalProcessing
open scoped BigOperators Matrix.Norms.L2Operator

/-- The printed Theorem-20 / Corollary-21 factor is established at the
functional-calculus level and transported to the odd and the even singular
transform, with the `δ = 0` equality boundary. -/
example : SvtEqualityAtZero := Qatlib.Papers.QSingValue19.AlgorithmApps.clause1_equality_at_zero

/-- The printed factor dominates the rank-log weight at the explicit
threshold `2/(exp(7+2r) − 1)`, for every rank `r`. -/
example : ∀ r : ℕ, printedRobustnessAdequacy (printedRobustnessThreshold r) r :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause1_printed_robustness_threshold

/-- The concrete instance at rank zero. -/
example : printedRobustnessAdequacy (printedRobustnessThreshold 0) 0 :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause1_printed_robustness_threshold 0

/-- The source Lemma 22 / Lemma 23 rates degenerate to zero at degree zero. -/
example : ∀ δ m : ℝ, zeroDegreeBridgeRate δ = 0 ∧ zeroDegreeInteriorRate m δ = 0 :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause2_zero_degree_rates

/-- The compiled access ledger of a source word of length `d`. -/
example : ∀ d bitTime peakWorkspace : ℕ,
    (lcuWordLedger d bitTime peakWorkspace).dataQueries = d ∧
      (lcuWordLedger d bitTime peakWorkspace).phaseGates = d :=
  fun d bitTime peakWorkspace =>
    ⟨(Qatlib.Papers.QSingValue19.AlgorithmApps.clause4_ledger_counts d bitTime peakWorkspace).1,
      (Qatlib.Papers.QSingValue19.AlgorithmApps.clause4_ledger_counts d bitTime peakWorkspace).2.2.2⟩

/-- The concrete ledger at `d = 4`. -/
example : (lcuWordLedger 4 0 0).dataQueries = 4 ∧ (lcuWordLedger 4 0 0).projectorNots = 4 := by
  exact ⟨(Qatlib.Papers.QSingValue19.AlgorithmApps.clause4_ledger_counts 4 0 0).1, (Qatlib.Papers.QSingValue19.AlgorithmApps.clause4_ledger_counts 4 0 0).2.2.1⟩

/-! ## The printed factor is unconditional on its range -/

/-- The printed Theorem-20 / Corollary-21 factor dominates the rank-log weight
of the frozen general route on the whole perturbation range
`0 < δ ≤ 2/(exp(7+2r) − 1)`: the adequacy comparison is a *derived* fact
there, not a hypothesis. -/
example : ∀ r : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ printedRobustnessThreshold r →
    printedRobustnessAdequacy δ r :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause1_printed_adequacy_in_range

/-- The same comparison in its explicit numerical form. -/
example : ∀ r : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ printedRobustnessThreshold r →
    2 + quasicommutatorConstant * hermitianRankLogWeight r ≤ modulusRobustnessFactor δ :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause1_printed_factor_dominates

/-- The concrete instance at rank zero and at the threshold itself. -/
example : printedRobustnessAdequacy (printedRobustnessThreshold 0) 0 :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause1_printed_adequacy_in_range 0 (printedRobustnessThreshold 0)
    (printedRobustnessThreshold_pos 0) (le_refl _)

/-- The perturbation threshold is positive for every rank. -/
example : ∀ r : ℕ, 0 < printedRobustnessThreshold r :=
  printedRobustnessThreshold_pos

/-- The odd singular-transform robustness holds on the range without any
adequacy hypothesis. -/
example : ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (A B : Matrix O I ℂ) (f : ℝ → ℂ) (ω : ℝ → ℝ), ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
    ModulusOfContinuity f ω → 0 < ‖A - B‖ → IsOddFunction f →
    ‖A - B‖ ≤ printedRobustnessThreshold
      (min (hermitianDilation A).rank (hermitianDilation B).rank) →
    ‖oddSingularTransform A f - oddSingularTransform B f‖ ≤
      modulusRobustnessFactor ‖A - B‖ * ω ‖A - B‖ :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause1_odd_printed_robustness_range

/-- The even singular-transform robustness holds on the range without any
adequacy hypothesis. -/
example : ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (A B : Matrix O I ℂ) (f : ℝ → ℂ) (ω : ℝ → ℝ), ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
    ModulusOfContinuity f ω → 0 < ‖A - B‖ → IsEvenFunction f →
    ‖A - B‖ ≤ printedRobustnessThreshold
      (min (hermitianDilation A).rank (hermitianDilation B).rank) →
    ‖rightSingularTransform A f - rightSingularTransform B f‖ ≤
      modulusRobustnessFactor ‖A - B‖ * ω ‖A - B‖ :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause1_even_printed_robustness_range

/-! ## The degree homogeneity and the degenerate instances of the source
Lemma 22 / Lemma 23 rates -/

/-- The printed Lemma 22 bound is exactly degree-one homogeneous. -/
example : ∀ n : ℕ, ∀ δ : ℝ,
    polynomialRobustnessBound n δ = (n : ℝ) * polynomialRobustnessBound 1 δ :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause2_bridge_rate_homogeneous

/-- The printed Lemma 23 interior rate is exactly degree-one homogeneous. -/
example : ∀ n : ℕ, ∀ m δ : ℝ,
    interiorRobustnessRate n m δ = (n : ℝ) * interiorRobustnessRate 1 m δ :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause2_interior_rate_homogeneous

/-- Both rates are monotone in the polynomial degree. -/
example : ∀ n n' : ℕ, ∀ δ : ℝ, n ≤ n' →
    polynomialRobustnessBound n δ ≤ polynomialRobustnessBound n' δ :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause2_bridge_rate_mono

example : ∀ n n' : ℕ, ∀ m δ : ℝ, 0 ≤ δ → n ≤ n' →
    interiorRobustnessRate n m δ ≤ interiorRobustnessRate n' m δ :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause2_interior_rate_mono

/-- The degenerate instances: the boundary `m = 1` and the non-negativity for
a non-negative perturbation. -/
example : ∀ n : ℕ, ∀ δ : ℝ, interiorRobustnessRate n 1 δ = 0 :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause2_interior_rate_at_boundary

example : ∀ n : ℕ, ∀ δ : ℝ, 0 ≤ polynomialRobustnessBound n δ :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause2_bridge_rate_nonneg

example : ∀ n : ℕ, ∀ m δ : ℝ, 0 ≤ δ → 0 ≤ interiorRobustnessRate n m δ :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause2_interior_rate_nonneg

/-! ## The Childs–Wiebe node and recovery ledger -/

/-- The natural-valued repetition node coincides with the frozen integer
node. -/
example : ∀ η : ℝ, ∀ k : ℕ, ((integerNode η k : Int) : ℝ) = (integerNodeNat η k : ℝ) :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause8_node_value

/-- The concrete node at the source's `η` interval and at order one. -/
example : ((integerNode (308 / 1000 : ℝ) 1 : Int) : ℝ) = (integerNodeNat (308 / 1000) 1 : ℝ) :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause8_node_value (308 / 1000) 1

/-- The integrality identity `e^{γ(k+1)} = N` at a concrete instance. -/
example : Real.exp (correctedGamma (308 / 1000 : ℝ) 1 * 2) = (integerNodeNat (308 / 1000) 1 : ℝ) :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause8_node_integral (308 / 1000) (by norm_num) (by norm_num) 1 (by norm_num) 1 (by norm_num)
    1 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The number of exponentials of the corrected run fits inside the source
Eq. (67) budget, at a concrete instance. -/
example : ∀ η : ℝ, 305 / 1000 < η → η < 312 / 1000 → ∀ k : ℕ, 1 ≤ k →
    ∀ m : ℕ, 1 ≤ m → ∀ h t ε β : ℝ, 0 < h → 0 < t → 0 < ε → 0 < β → β < 1 →
      (exponentialCount η k m (retryCountNat (m : ℝ) h t ε β k) : ℝ) ≤
        eq67Budget η k m (retryCountNat (m : ℝ) h t ε β k) :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause8_exponential_count_within_budget

/-- The recovery loop ledger: `3r` attempts, `2r` tolerated failures, `5r`
repair steps. -/
example : ∀ r : ℕ, retryAttemptCount r = 3 * r ∧ retryToleratedFailures r = 2 * r ∧
    retryStepBudget r = 5 * r :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause8_recovery_ledger

/-- The recovery failure tail at a concrete instance: one round, every attempt
failing with probability `1/2`. -/
example : MeasureProb (retryState 3 (fun _ => (1 / 2 : ℝ))) (retryExhausted 1)
    ≤ retryFailureBound 1 :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause8_recovery_tail 1 (by norm_num) (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (fun _ => by norm_num)

/-- The recovery failure bound is a genuine tail: it is below one and it
decreases with the number of rounds. -/
example : ∀ r : ℕ, 0 < r → retryFailureBound r < 1 ∧
    ∀ r' : ℕ, r ≤ r' → retryFailureBound r' ≤ retryFailureBound r :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause8_recovery_failure_bound

/-! ## The Low–Chuang source word consumer -/

/-- A compiled Low–Chuang source word exists for every source polynomial
pair, and its gate counts are the counts of the source cost model. -/
example : ∀ d : ℕ, ∀ A Qt : Polynomial ℝ, Even d → 0 < d →
    A.comp (-Polynomial.X) = A → Qt.comp (-Polynomial.X) = -Qt →
    A.degree ≤ (d : WithBot ℕ) → Qt.degree < (d : WithBot ℕ) →
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      A.eval x * A.eval x + (1 - x * x) * (Qt.eval x * Qt.eval x) ≤ 1) →
    A.eval 1 = 1 → ∃ (w : SourceWordPlan), w.phaseGates = d - 1 ∧
      w.projectorNots = 2 * ((d - 1) / 2) ∧ w.boundaryRotations = 2 :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_source_word_charges_ledger

-- The concrete gate counts of a two-step compiled source word. -/
example : ({ gamma0 := 0, gamma1 := 0, psis := [0, 0] } : SourceWordPlan).phaseGates = 2 ∧
    ({ gamma0 := 0, gamma1 := 0, psis := [0, 0] } : SourceWordPlan).projectorNots = 2 ∧
    ({ gamma0 := 0, gamma1 := 0, psis := [0, 0] } : SourceWordPlan).boundaryRotations = 2 := by
  simp [SourceWordPlan.phaseGates, SourceWordPlan.projectorNots,
    SourceWordPlan.boundaryRotations]

/-- The gate counts of a compiled source word are the counts of the
compiled-word ledger of the source cost model. -/
example : ∀ (w : SourceWordPlan) (bitTime peakWorkspace : ℕ),
    w.phaseGates = (lcuWordLedger w.phaseGates bitTime peakWorkspace).phaseGates ∧
      w.projectorNots = (lcuWordLedger w.phaseGates bitTime peakWorkspace).projectorNots :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_source_word_matches_compiled_ledger

/-! ## The Low–Chuang walk frame, the sparse simulation word and the source
Theorem 13 -/

/-- The source Theorem 13 of Childs–Wiebe, in the corrected norm-sensitive
form: every Figure-3 protocol that implements `V = Σ_m C_m U_m` coefficientwise
succeeds on a normalized input with probability at most
`‖Vψ‖² / (Σ_m |C_m|)²`. -/
example : Qatlib.Concepts.CoherentSim.ResetDiscard.Theorem13Corrected :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause8_theorem13_corrected

/-- The zero oracle is a genuine sparse oracle, so the walk frame of the
Low–Chuang sparse simulation is constructible from actual data. -/
def zeroOracle (d : ℕ) : LqSparseOracle 0 d 1 where
  H := 0
  entries := fun _ => []
  entries_complete := by
    intro o i hi
    simp [Matrix.zero_apply] at hi
  entries_sound := by
    intro o p hp
    simp at hp
  row_bound := by
    intro o
    simp
  hermitian := by
    simp
  entry_bound := by
    intro o i
    simp

/-- The walk frame of the Low–Chuang sparse simulation is a *construction
output* of an actual sparse oracle: the frozen clause that takes the frame as
a hypothesis is instantiated at a constructed frame. -/
example : ∀ (d : ℕ) (b : ℝ), 0 < d → 0 < b → ∀ O : LqSparseOracle 0 d b,
    ∃ (L R : Matrix (Fin 2 × Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)
      (S : Matrix (Fin 2 × Fin (2 ^ 0)) (Fin 2 × Fin (2 ^ 0)) ℂ),
      LqWalkFrame ((d : ℝ) * b)⁻¹ O.H L R S :=
  fun d b hd hb O => Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_walk_frame_constructed (d := d) (b := b) (O := O) hd hb

/-- The concrete zero instance: the frame of the zero oracle exists. -/
example : ∃ (L R : Matrix (Fin 2 × Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)
    (S : Matrix (Fin 2 × Fin (2 ^ 0)) (Fin 2 × Fin (2 ^ 0)) ℂ),
    LqWalkFrame (((1 : ℕ) : ℝ) * 1)⁻¹ (zeroOracle 1).H L R S := by
  refine Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_walk_frame_constructed (O := zeroOracle 1) (by norm_num) (by norm_num)

/-- The full sparse simulation of the source Theorem 3, with the frame
constructed from the oracle rather than assumed. -/
example : ∀ (d : ℕ) (b : ℝ), 0 < d → 0 < b → ∀ O : LqSparseOracle 0 d b,
    (∃ (L R : Matrix (Fin 2 × Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)
        (S : Matrix (Fin 2 × Fin (2 ^ 0)) (Fin 2 × Fin (2 ^ 0)) ℂ),
        LqWalkFrame ((d : ℝ) * b)⁻¹ O.H L R S) ∧
      ∀ (L R : Matrix (Fin 2 × Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)
        (S : Matrix (Fin 2 × Fin (2 ^ 0)) (Fin 2 × Fin (2 ^ 0)) ℂ),
        LqWalkFrame ((d : ℝ) * b)⁻¹ O.H L R S →
          ∀ (t ε : ℝ), 0 ≤ t → 0 < ε → ε ≤ 1 / 2 →
            SparseSimulationWord 0 d b O L R S t ε :=
  fun d b hd hb O => Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_sparse_simulation_from_oracle (d := d) (b := b) (O := O) hd hb

/-- The compiled sparse-simulation word has `2·(Q−1)` phase gates, and those
phase gates are charged to the compiled-word ledger of the source cost model. -/
example : ∀ (Q bitTime peakWorkspace : ℕ),
    (lcuWordLedger (2 * (Q - 1)) bitTime peakWorkspace).phaseGates = 2 * (Q - 1) ∧
      (lcuWordLedger (2 * (Q - 1)) bitTime peakWorkspace).dataQueries = 2 * (Q - 1) ∧
      (lcuWordLedger (2 * (Q - 1)) bitTime peakWorkspace).adjointQueries = 2 * (Q - 1) :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_sparse_word_charges_ledger

/-- The near-optimal window counts of the source route: the lower bound, the
two upper bounds and the length budget. -/
example : ∀ (d : ℕ) (b t ε : ℝ), 0 < d → 0 < b → 0 ≤ t → 0 < ε → ε ≤ 1 / 2 →
    3 * (t * (d : ℝ) * b) ≤ (lcCorrectedQ (t * (d : ℝ) * b) (ε / 8) : ℝ) ∧
      2 * ((lcCorrectedQ (t * (d : ℝ) * b) (ε / 8) : ℝ) - 1) ≤
        8 * (Real.log (32 / (ε / 8)) /
          Real.log (1 + Real.log (32 / (ε / 8)) / max (t * (d : ℝ) * b) 1) + 2) ∧
      2 * ((lcCorrectedQ (t * (d : ℝ) * b) (ε / 8) : ℝ) - 1) ≤
        2 * (3 * (t * (d : ℝ) * b) + 3 * Real.log (32 / (ε / 8)) + 8) :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_window_count_bounds

/-- The source Eq. (17) length budget of the corrected window count. -/
example : ∀ τ ε : ℝ, τ + 1 ≤ (lcCorrectedQ τ ε : ℝ) :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_window_length_budget

/-- The corrected window count never drops below four windows. -/
example : ∀ τ ε : ℝ, 4 ≤ lcuWindowCount τ ε :=
  Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_window_count_at_least_four

/-! The whole endpoint of the construction is axiom-clean. -/
#print axioms clause1_endpoint
#print axioms clause2_endpoint
#print axioms clause2_endpoint
#print axioms clause3_endpoint
#print axioms clause4_endpoint
#print axioms clause5_endpoint
#print axioms clause6_endpoint
#print axioms clause7_endpoint
#print axioms clause8_endpoint
#print axioms clause9_endpoint
#print axioms Qatlib.Papers.QSingValue19.AlgorithmApps.clause8_theorem13_corrected
#print axioms Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_walk_frame_constructed
#print axioms Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_sparse_simulation_constructed
#print axioms Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_sparse_simulation_from_oracle
#print axioms Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_sparse_word_charges_ledger
#print axioms Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_window_count_bounds
#print axioms Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_window_length_budget
#print axioms Qatlib.Papers.QSingValue19.AlgorithmApps.clause9_window_count_at_least_four

end QatlibTests.LcuQsvtExecutionRegression


/-! # The certified layer-stripping stability endpoint `certified_layer_strip_cost_and_error_bounds` on a degenerate instance. -/

namespace QatlibTests.LcuLayerStrippingStabilityRegression

set_option autoImplicit false
set_option maxHeartbeats 800000

open Polynomial

/-! ## The degenerate fixed point `(A, B) = (1, 0)` of the exact stripping step

On the constant pair the exact stripping step reads off `γ = 0` and returns
the pair unchanged, so the ideal run is stationary and every hypothesis of
`certified_layer_strip_cost_and_error_bounds` is discharged by a computation. -/

private theorem regC1 : layerC (0 : ℂ) = 1 := by
  norm_num [layerC]

private theorem regRefA : certRefA (0 : ℂ) (C (1 : ℂ)) 0 = C (1 : ℂ) := by
  simp [certRefA, regC1]

private theorem regRefB : certRefB (0 : ℂ) (C (1 : ℂ)) 0 = 0 := by
  simp [certRefB, regC1]

private theorem regRead0 : (0 : Polynomial ℂ).coeff 0 / (C (1 : ℂ)).coeff 0 = 0 := by
  simp

/-- The ideal exact run is stationary on the fixed point `(1, 0)`. -/
private theorem regIdealPair (k : ℕ) :
    idealPair (C (1 : ℂ)) 0 k = (C (1 : ℂ), 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [idealPair_succ, ih, stepPair,
      show (layerStripStepSU2 (C (1 : ℂ)) 0).2.1
          = certRefA ((0 : Polynomial ℂ).coeff 0 / (C (1 : ℂ)).coeff 0) (C (1 : ℂ)) 0 from
        (certRefA_eq_step _ _).symm,
      regRead0, regRefA,
      show (layerStripStepSU2 (C (1 : ℂ)) 0).2.2
          = certRefB ((0 : Polynomial ℂ).coeff 0 / (C (1 : ℂ)).coeff 0) (C (1 : ℂ)) 0 from
        (certRefB_eq_step _ _).symm,
      regRead0, regRefB]

/-- Every coefficient of the fixed-point pair is bounded by one. -/
private theorem regCoeffBound : ∀ i : ℕ, ‖(C (1 : ℂ)).coeff i‖ ≤ 1 ∧ ‖(0 : Polynomial ℂ).coeff i‖ ≤ 1 := by
  intro i
  cases i with
  | zero => simp
  | succ i =>
    have h : ¬((i + 1 : ℕ) = 0) := by omega
    rw [Polynomial.coeff_C, ite_eq_right h]
    constructor <;> simp

/-- The one-step exact certified run on the fixed point `(1, 0)`. -/
private noncomputable def regRun1 : CertLayerStrip (1 : ℝ) (1 : ℝ) (C (1 : ℂ)) 0 :=
  CertLayerStrip.more (C (1 : ℂ)) 0
    ⟨0, C (1 : ℂ), 0, by simp,
      by
        intro i
        rw [regRefA]
        simp, by
        intro i
        rw [regRefB]
        simp⟩
    (by simp)
    (CertLayerStrip.stop (C (1 : ℂ)) 0)

private theorem regRun1_steps : regRun1.certSteps = 1 := rfl

private theorem regRun1_pairAt (k : ℕ) :
    regRun1.certPairAt k = (C (1 : ℂ), 0) := by
  cases k with
  | zero => rfl
  | succ k => rfl

/-- **The certified stripping account on the fixed point
`(1, 0)`**: the one-step certified run records exactly one read-off, the
certified operation account `4 * 1 ^ 2 + 12 * 1 = 16`, and its read-off error
obeys the explicit recursion `certPhaseBound`. -/
private theorem certified_stripping_fixed_point :
    regRun1.certGammas.length = 1 ∧
      regRun1.certOps = 4 * 1 ^ 2 + 12 * 1 ∧
      ‖regRun1.certGammas.getD 0 0 - idealGamma (C (1 : ℂ)) 0 0‖
        ≤ certPhaseBound (1 : ℝ) 1 1 0 0 := by
  have hex : LayerStripExact (C (1 : ℂ)) 0 1 :=
    layerStripExact_of_pos _ _ 1 (by simp) (by norm_num)
  have hγcI : ∀ k < 1, (1 : ℝ) ≤ ‖(idealPair (C (1 : ℂ)) 0 k).1.coeff 0‖ := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [regIdealPair]
    simp
  have hmag : ∀ k ≤ 1, ∀ i,
      ‖(regRun1.certPairAt k).1.coeff i‖ ≤ 1 ∧ ‖(regRun1.certPairAt k).2.coeff i‖ ≤ 1
        ∧ ‖(idealPair (C (1 : ℂ)) 0 k).1.coeff i‖ ≤ 1
        ∧ ‖(idealPair (C (1 : ℂ)) 0 k).2.coeff i‖ ≤ 1 := by
    intro k _ i
    rw [regRun1_pairAt k, regIdealPair k]
    exact ⟨(regCoeffBound i).1, (regCoeffBound i).2,
      (regCoeffBound i).1, (regCoeffBound i).2⟩
  obtain ⟨hlen, hops, hstab⟩ := certified_layer_strip_cost_and_error_bounds (η := 1) (γc := 1) (M := 1) (δ0 := 0) (by norm_num)
    (C (1 : ℂ)) 0 (C (1 : ℂ)) 0 regRun1 hex hγcI hmag (fun i => ⟨by simp, by simp⟩)
  refine ⟨hlen, ?_, ?_⟩
  · rw [hops, regRun1_steps]
  · exact (hstab 0 (by rw [regRun1_steps]; omega)).2 (by rw [regRun1_steps]; omega)

/-- The certified account of the fixed-point run is the numeral `16`. -/
example : regRun1.certOps = 16 := by
  have h := certified_stripping_fixed_point.2.1
  rw [h]
  norm_num

/-! The `certified_layer_strip_cost_and_error_bounds` consumption is axiom-clean and uses only the project
whitelist. -/
#print axioms certified_stripping_fixed_point
#print axioms certified_layer_strip_cost_and_error_bounds

end QatlibTests.LcuLayerStrippingStabilityRegression
