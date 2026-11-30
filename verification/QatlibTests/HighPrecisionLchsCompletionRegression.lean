/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.LchsSimulation.Kernel.NearExponentialLchsKernel
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Value
public import Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchs
public import Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram
open Qatlib.Concepts.LchsSimulation.Kernel
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteTailProgram.Kernel
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined

/-!
# Strict regression for the high-precision LCHS construction continuation

This anchor exercises every formal implementation of the package: the object
definitions of `HighPrecisionLchsCompletionModel` and the statements of
`HighPrecisionLchsCompletion`.  Nothing else is imported.

The regression checks the kernel-domain boundary hierarchy and the
inhomogeneous split, the loaded rule, the composite coefficient mass, the
polylogarithmic precision budget and the evaluation count, and the Gibbs
partition function, filter success probability, observable range and filter
fee.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibTests.HighPrecisionLchsCompletionRegression
open MeasureTheory Set Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

/-! ## The open/closed kernel domain boundary -/

/-- The actual near-exponential kernel is differentiable on the closed lower
half-plane: it supplies the closed-domain differentiability that the contour
argument consumes. -/
example : DifferentiableOn ℂ (Qatlib.Concepts.LchsSimulation.Kernel.highKernelF (1 / 2)) {z : ℂ | z.im ≤ 0} := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause30_actual_kernel_closed_differentiable (1 / 2)

/-- The actual near-exponential kernel is continuous on the closed lower
half-plane. -/
example : ContinuousOn (Qatlib.Concepts.LchsSimulation.Kernel.highKernelF (1 / 2)) {z : ℂ | z.im ≤ 0} := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause30_actual_kernel_closed_continuous (1 / 2)

/-- Closed-domain differentiability implies closed-domain continuity and
open-domain analyticity. -/
example : ContinuousOn (Qatlib.Concepts.LchsSimulation.Kernel.highKernelF (1 / 2)) {z : ℂ | z.im ≤ 0} ∧
    AnalyticOn ℂ (Qatlib.Concepts.LchsSimulation.Kernel.highKernelF (1 / 2)) {z : ℂ | z.im < 0} := by
  have h := Qatlib.Concepts.RandCompile.ChannelBudget.clause30_actual_kernel_closed_differentiable (1 / 2)
  exact ⟨clause30_closed_differentiable_gives_closed_continuity h,
    clause30_closed_differentiable_gives_open_analyticity h⟩

/-- The open lower half-plane is open, so that closed-domain differentiability
really does give analyticity on the interior. -/
example : IsOpen lowerOpenHalfPlane := Qatlib.Concepts.RandCompile.ChannelBudget.clause30_lower_open_half_plane_is_open

/-! ## The inhomogeneous representation and its source -/

/-- The forced response splits into the homogeneous propagator and the Duhamel
source integral. -/
example {I : Type} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℂ) (b : ℝ → QState I) (s t : ℝ) (v : QState I) :
    lchsForcedResponse A b s v t =
      orderedEvolution A s t *ᵥ v + lchsSourceIntegral A b s t := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause30_inhomogeneous_decomposition A b s t v

/-- The source integral is the Duhamel integral against the later propagator. -/
example {I : Type} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℂ) (b : ℝ → QState I) (s t : ℝ) :
    lchsSourceIntegral A b s t = ∫ u in s..t, orderedEvolution A u t *ᵥ b u := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause30_source_is_duhamel_integral A b s t

/-- The source contribution is charged by the classical source mass. -/
example {I : Type} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℂ) (b : ℝ → QState I) (s t : ℝ)
    (hA : Continuous A) (hb : Continuous b)
    (hPSD : ∀ u, (A u + (A u)ᴴ).PosSemidef) (hst : s ≤ t) :
    ‖toEuclidean_fromVec (lchsSourceIntegral A b s t)‖
      ≤ ∫ u in s..t, ‖toEuclidean_fromVec (b u)‖ := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause30_source_integral_norm_le A b s t hA hb hPSD hst

/-! ## The legal correction of the per-cell premise -/

/-- The supremum of the operator norm of the `2Q`-th derivative is attained on
the compact cell, so the supremum form of the per-cell premise and the
single-evaluation-point form coincide. -/
example {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ}
    (Φ : ℝ → Matrix I I ℂ) (a h : ℝ) (hpos : 0 < h)
    (hcont : Continuous fun k => ‖iteratedDeriv (2 * Q) Φ k‖) :
    ∃ k ∈ Icc a (a + h),
      ‖iteratedDeriv (2 * Q) Φ k‖ =
        sSup ((Icc a (a + h)).image (fun j => ‖iteratedDeriv (2 * Q) Φ j‖)) := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause30_correction_supremum_attained Φ a h hpos hcont

/-! ## The loaded rule -/

/-- The loaded rule of order two is exact on polynomials of degree at most
three, and its total weight is two. -/
example : ∑ q, (loadedGaussRule 2 (by norm_num)).weight q = 2 ∧
    ∀ p : Polynomial ℝ, p.natDegree ≤ 3 →
      ∫ x in (-1 : ℝ)..1, p.eval x =
        ∑ q, (loadedGaussRule 2 (by norm_num)).weight q *
          p.eval ((loadedGaussRule 2 (by norm_num)).node q) := by
  exact ⟨Qatlib.Concepts.RandCompile.ChannelBudget.clause31_loaded_rule_weight_sum 2 (by norm_num), Qatlib.Concepts.RandCompile.ChannelBudget.clause31_loaded_rule_exact 2 (by norm_num)⟩

/-- The loaded rule has strictly positive weights and interior nodes. -/
example : (∀ q, 0 < (loadedGaussRule 3 (by norm_num)).weight q) ∧
    (∀ q, (loadedGaussRule 3 (by norm_num)).node q ∈ Ioo (-1) 1) := by
  exact ⟨Qatlib.Concepts.RandCompile.ChannelBudget.clause31_loaded_rule_weight_pos 3 (by norm_num), Qatlib.Concepts.RandCompile.ChannelBudget.clause31_loaded_rule_node_mem 3 (by norm_num)⟩

/-! ## The composite coefficient mass -/

/-- The composite rule's coefficient mass is at most `2K / highKernelC β`,
independently of the number of cells and of the order. -/
example : ∑ m : Fin 4, ∑ q : Fin 3,
    ‖compositeCoefficients 2 (loadedGaussRule 3 (by norm_num)).node
      (loadedGaussRule 3 (by norm_num)).weight (fun k => Qatlib.Concepts.LchsSimulation.Kernel.highKernelG (1 / 2) k) m q‖
      ≤ (2 * 2 : ℝ) / Qatlib.Concepts.LchsSimulation.Kernel.highKernelC (1 / 2) := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause31_composite_coefficient_mass 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (loadedGaussRule 3 (by norm_num))

/-- The same bound holds for a different cell count and order. -/
example : ∑ m : Fin 7, ∑ q : Fin 2,
    ‖compositeCoefficients 5 (loadedGaussRule 2 (by norm_num)).node
      (loadedGaussRule 2 (by norm_num)).weight (fun k => Qatlib.Concepts.LchsSimulation.Kernel.highKernelG (1 / 2) k) m q‖
      ≤ (2 * 5 : ℝ) / Qatlib.Concepts.LchsSimulation.Kernel.highKernelC (1 / 2) := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause31_composite_coefficient_mass 5 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (loadedGaussRule 2 (by norm_num))

/-! ## Polylogarithmic precision and the evaluation count -/

/-- The per-cell node count grows at most logarithmically in the requested
precision. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
    (compositeNodeCount (1 / 2) 4 ε : ℝ) * Real.log 4 ≤
      c * Real.log 4 + |Real.log (1 / ε)| := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause31_node_count_polylog_in_precision (1 / 2) 4 (by norm_num) (by norm_num) (by norm_num)

/-- The published precision budget applies verbatim to this package's cell and
node counts. -/
example : 0 < (compositeCellCount 1 1 4 : ℝ) ∧ 0 < (compositeNodeCount (1 / 2) 4 (1 / 100) : ℝ) ∧
    (2 * 4 : ℝ) / compositeCellCount 1 1 4 ≤ 1 / (Real.exp 1 * 1 * 1) ∧
    (8 / (3 * Qatlib.Concepts.LchsSimulation.Kernel.highKernelC (1 / 2))) * 4 *
        ((2 * 4 : ℝ) / compositeCellCount 1 1 4) ^ ((2 : ℝ) * compositeNodeCount (1 / 2) 4 (1 / 100)) *
        (Real.exp 1 * 1 * 1 / 2) ^ ((2 : ℝ) * compositeNodeCount (1 / 2) 4 (1 / 100)) ≤ 1 / 100 := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause31_composite_precision_budget (1 / 2) 1 1 (1 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 4 (by norm_num)

/-- The total number of propagator evaluations is the product of the cell
count and the per-cell node count. -/
example : (compositeCostLedger (1 / 2) 1 1 4 (1 / 100)).propagatorEvaluations =
    compositeCellCount 1 1 4 * compositeNodeCount (1 / 2) 4 (1 / 100) := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause31_propagator_evaluation_count (1 / 2) 1 1 4 (1 / 100)

/-! ## The Gibbs input, the filter and the observable -/

/-- A concrete two-configuration Gibbs input. -/
def gibbsTestInput : GibbsInput (Fin 2) where
  energy := fun x => if x = 0 then 0 else 1
  observable := fun x => if x = 0 then 1 else -1
  temperature := 1
  filterLevel := 0

/-- The partition function of the concrete input is computed exactly. -/
example : partitionFunction gibbsTestInput = Real.exp 0 + Real.exp (-1) := by
  simp [partitionFunction, gibbsTestInput]

/-- The Gibbs probabilities of the concrete input are normalized. -/
example : ∑ x, gibbsProbability gibbsTestInput x = 1 := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause32_gibbs_probabilities_sum_to_one gibbsTestInput (by norm_num [gibbsTestInput])

/-- The partition function of the concrete input is strictly positive. -/
example : 0 < partitionFunction gibbsTestInput := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause32_partition_function_positive gibbsTestInput (by norm_num [gibbsTestInput])

/-- The filter success probability of the concrete input lies in the unit
interval, and the filter admits exactly the ground configuration. -/
example : 0 ≤ filterSuccessProbability gibbsTestInput ∧
    filterSuccessProbability gibbsTestInput ≤ 1 := by
  exact ⟨Qatlib.Concepts.RandCompile.ChannelBudget.clause32_filter_success_probability_nonneg gibbsTestInput (by norm_num [gibbsTestInput]),
    Qatlib.Concepts.RandCompile.ChannelBudget.clause32_filter_success_probability_le_one gibbsTestInput (by norm_num [gibbsTestInput])⟩

/-- The observable expectation of the concrete input is bounded by the
observable range. -/
example : |gibbsObservableExpectation gibbsTestInput| ≤ observableRange gibbsTestInput := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause32_gibbs_observable_expectation_bounded gibbsTestInput (by norm_num [gibbsTestInput])

/-- Every Gibbs probability is non-negative. -/
example : 0 ≤ gibbsProbability gibbsTestInput 0 := by
  exact Qatlib.Concepts.RandCompile.ChannelBudget.clause32_gibbs_probability_nonneg gibbsTestInput (by norm_num [gibbsTestInput]) 0

/-- The filter success probability of the concrete input is computed exactly:
only the ground configuration passes the filter. -/
example : filterSuccessProbability gibbsTestInput =
    Real.exp 0 / (Real.exp 0 + Real.exp (-1)) := by
  unfold filterSuccessProbability
  simp [gibbsProbability, partitionFunction, gibbsTestInput, filterEvent]

/-- The physical filter fee is at least the reciprocal of the success
probability. -/
example : 1 ≤ 1 / filterSuccessProbability gibbsTestInput := by
  refine Qatlib.Concepts.RandCompile.ChannelBudget.clause32_filter_success_fee gibbsTestInput (by norm_num [gibbsTestInput]) ?_
  rw [show filterSuccessProbability gibbsTestInput
      = Real.exp 0 / (Real.exp 0 + Real.exp (-1)) by
    unfold filterSuccessProbability
    simp [gibbsProbability, partitionFunction, gibbsTestInput, filterEvent]]
  positivity


/-! ## The refined layer of the construction -/

/-- The closed kernel domain is exactly the closure of the open one: the
source's closed-domain premise is the closure hypothesis. -/
example : closure lowerOpenHalfPlane = lowerClosedHalfPlane :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_closed_is_closure_of_open

/-- The two kernel domains differ by exactly the real axis. -/
example : kernelDomainGap = kernelFrontier :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_kernel_domain_gap_eq_frontier

/-- The frontier is exactly the set of real points. -/
example : kernelFrontier = {z : ℂ | z.im = 0} := by
  rfl

/-- The open-domain analyticity premise does **not** entail the closed-domain
continuity premise. -/
example : ¬ (∀ f : ℂ → ℂ, AnalyticOn ℂ f lowerOpenHalfPlane →
    ContinuousOn f lowerClosedHalfPlane) := by
  intro hall
  exact Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_frontier_indicator_not_continuous_closed
    (hall (frontierIndicator : ℂ → ℂ) Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_frontier_indicator_analytic_open)

/-- The witness `frontierIndicator` really is analytic on the open half
plane. -/
example : AnalyticOn ℂ (frontierIndicator : ℂ → ℂ) lowerOpenHalfPlane :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_frontier_indicator_analytic_open

/-- The closed-domain continuity premise does **not** entail the open-domain
analyticity premise. -/
example : ¬ (∀ f : ℂ → ℂ, ContinuousOn f lowerClosedHalfPlane →
    AnalyticOn ℂ f lowerOpenHalfPlane) := by
  intro hall
  exact Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_conj_not_analytic_open
    (hall (conj : ℂ → ℂ) Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_conj_continuous_closed)

/-- The conjugation is continuous on the closed half-plane. -/
example : ContinuousOn (conj : ℂ → ℂ) lowerClosedHalfPlane :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_conj_continuous_closed

/-- The discrete source coefficient is the source-side counterpart of the
composite coefficient. -/
example (K : ℕ) (node weight : Fin 3 → ℝ) (κ : ℝ → ℂ) (m : Fin 2) (q : Fin 3) :
    sourceCellCoefficient K node weight κ m q
      = (((compositeCellWidth K 2 / 2 : ℝ) : ℂ) * ((weight q : ℝ) : ℂ)) *
        κ (compositeNodeAt K node m q) :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_discrete_source_coefficient K node weight κ m q

/-- The `l1` mass of the source coefficient family is bounded by the cell
width, the total weight and the kernel bound. -/
example (K : ℕ) (node weight : Fin 3 → ℝ) (κ : ℝ → ℂ) (κbound : ℝ)
    (hκ : ∀ k, ‖κ k‖ ≤ κbound) (hκb : 0 ≤ κbound) (m : Fin 2) :
    (∑ q : Fin 3, ‖sourceCellCoefficient K node weight κ m q‖)
      ≤ (compositeCellWidth K 2) * (∑ q : Fin 3, |weight q|) * κbound :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_source_cell_mass_le K node weight κ κbound hκ hκb m

/-- The source coefficient mass does not grow with the number of composite
cells. -/
example (K : ℕ) (node weight : Fin 3 → ℝ) (κ : ℝ → ℂ) (κbound : ℝ)
    (hκ : ∀ k, ‖κ k‖ ≤ κbound) (hκb : 0 ≤ κbound) :
    sourceCoefficientMass 2 K node weight κ
      ≤ (2 * K : ℝ) * (∑ q : Fin 3, |weight q|) * κbound :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_source_mass_independent_of_cells K node weight κ κbound hκ hκb (by norm_num)

/-- The discrete source term of the trivial source is zero. -/
example (K : ℕ) (node weight : Fin 3 → ℝ) (κ : ℝ → ℂ) :
    discreteSourceTerm 2 K node weight κ (fun _ => (0 : QState (Fin 1))) = 0 :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_discrete_source_zero_of_zero K node weight κ

/-- The operator norm of the all-ones matrix of size `d` is exactly `d`. -/
example (d : ℕ) (hd : 0 < d) : ‖allOnesMatrix d‖ = (d : ℝ) :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_all_ones_operator_norm d hd

/-- The scalar (entrywise) supremum does not bound the operator norm: the
dimension factor is real. -/
example (d : ℕ) (hd : 1 < d) : entrywiseSup (allOnesMatrix d) = 1 ∧
    1 < ‖allOnesMatrix d‖ :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_entrywise_sup_does_not_bound_operator_norm d hd

/-- The operator norm is submultiplicative: this is the premise that the
scalar supremum does not discharge. -/
example (A B : Matrix (Fin 2) (Fin 2) ℂ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_operator_norm_submultiplicative A B

/-- The number of node/weight pairs to load is the product of the cell count
and the node count. -/
example (M Q : ℕ) : loadingCount M Q = M * Q :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause31_loading_count M Q

/-- The loading precision is logarithmic in the reciprocal accuracy. -/
example (ε : ℝ) : loadingBits ε = Nat.ceil (Real.log (1 / ε) / Real.log 2) + 1 :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause31_loading_bits_logarithmic ε

/-- The linear-combination-of-unitaries encoding needs at least one
amplitude-amplification round. -/
example (K : ℕ) (node weight : Fin 3 → ℝ) (κ : ℝ → ℂ) :
    1 ≤ amplificationRounds 2 K node weight κ :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause31_amplification_rounds_pos 2 K node weight κ

/-- The product of two non-unitary factors is bounded by the product of the
factor bounds. -/
example (δ : ℝ) (hδ : 0 ≤ δ) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ‖A‖ ≤ 1 + δ) (hB : ‖B‖ ≤ 1 + δ) : ‖A * B‖ ≤ (1 + δ) ^ 2 :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause32_product_norm_le δ hδ A B hA hB

/-- The relative error of a product of `n` near-unitary factors. -/
example (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    (1 + δ) ^ n - 1 ≤ n * δ * (1 + δ) ^ n :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause32_relative_error_le n δ hδ

/-- The physical fee of the filter is the reciprocal of the success
probability, and the observable read-out cost is the Gibbs sample count. -/
example (g : GibbsInput (Fin 1)) :
    filterRoundCount g = 1 / filterSuccessProbability g ∧
      ∀ ε δ : ℝ, observableSampleCount g ε δ = gibbsSampleCount g ε δ :=
  Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause32_fee_endpoint g

/-- **Endpoint of the clause-30 contract** in the refined layer. -/
example : (closure lowerOpenHalfPlane = lowerClosedHalfPlane) ∧
    (kernelDomainGap = kernelFrontier) ∧
    (¬ (∀ f : ℂ → ℂ, AnalyticOn ℂ f lowerOpenHalfPlane →
      ContinuousOn f lowerClosedHalfPlane)) ∧
    (¬ (∀ f : ℂ → ℂ, ContinuousOn f lowerClosedHalfPlane →
      AnalyticOn ℂ f lowerOpenHalfPlane)) ∧
    (∀ (Q M : ℕ) (K : ℕ) (node weight : Fin Q → ℝ) (κ : ℝ → ℂ),
      ∀ m : Fin M, ∀ q : Fin Q,
        sourceCellCoefficient K node weight κ m q
          = (((compositeCellWidth K M / 2 : ℝ) : ℂ) * ((weight q : ℝ) : ℂ)) *
            κ (compositeNodeAt K node m q)) ∧
    (∀ (d : ℕ), 0 < d → ‖allOnesMatrix d‖ = (d : ℝ)) ∧
    (∀ (d : ℕ), 1 < d → entrywiseSup (allOnesMatrix d) = 1 ∧
      1 < ‖allOnesMatrix d‖) ∧
    (∀ (Q M : ℕ) (K : ℕ) (node weight : Fin Q → ℝ) (κ : ℝ → ℂ),
      ∀ m : Fin M, ∀ q : Fin Q,
        sourceCellCoefficient K node weight κ m q = compositeCoefficients K node weight κ m q) ∧
    (∀ (Q M : ℕ) (K : ℕ) (node weight : Fin Q → ℝ) (κ : ℝ → ℂ),
      sourceCoefficientMass M K node weight κ = compositeCoefficientMass M K node weight κ) ∧
    (∀ Q : ℕ, ∀ c h : ℝ, lchs30CellRemainder Q c 0 h = 0) ∧
    (∀ Q : ℕ, ∀ c h : ℝ, ∀ s s' : ℝ, 0 ≤ c → 0 ≤ h → s ≤ s' →
      lchs30CellRemainder Q c s h ≤ lchs30CellRemainder Q c s' h) ∧
    (∀ Q M : ℕ, ∀ c s h : ℝ,
      lchs30CompositeRemainder Q M c s h = c * s * ((M : ℝ) * h) * h ^ (2 * Q)) ∧
    (∀ (E : Type _) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f f' f'' : ℝ → E) (a b : ℝ),
      (∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x) →
      (∀ x ∈ Set.uIcc a b, HasDerivAt f' (f'' x) x) →
      ContinuousOn f' (Set.uIcc a b) → ContinuousOn f'' (Set.uIcc a b) →
      f b - f a - (b - a) • f' a = ∫ y in a..b, (b - y) • f'' y) ∧
    (∀ (E : Type _) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f f' f'' : ℝ → E) (a b : ℝ) (C : ℝ), a ≤ b →
      (∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x) →
      (∀ x ∈ Set.uIcc a b, HasDerivAt f' (f'' x) x) →
      ContinuousOn f' (Set.uIcc a b) → ContinuousOn f'' (Set.uIcc a b) →
      (∀ x ∈ Set.uIcc a b, ‖f'' x‖ ≤ C) →
      ‖f b - f a - (b - a) • f' a‖ ≤ C * (b - a) ^ 2 / 2) ∧
    (∀ (Φ Φ' Φ'' : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ),
      (∀ x ∈ Set.uIcc a b, HasDerivAt Φ (Φ' x) x) →
      (∀ x ∈ Set.uIcc a b, HasDerivAt Φ' (Φ'' x) x) →
      ContinuousOn Φ' (Set.uIcc a b) → ContinuousOn Φ'' (Set.uIcc a b) →
      Φ b - Φ a - (b - a) • Φ' a = ∫ y in a..b, (b - y) • Φ'' y) ∧
    (∀ (Φ Φ' Φ'' : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ) (C : ℝ), a ≤ b →
      (∀ x ∈ Set.uIcc a b, HasDerivAt Φ (Φ' x) x) →
      (∀ x ∈ Set.uIcc a b, HasDerivAt Φ' (Φ'' x) x) →
      ContinuousOn Φ' (Set.uIcc a b) → ContinuousOn Φ'' (Set.uIcc a b) →
      (∀ x ∈ Set.uIcc a b, ‖Φ'' x‖ ≤ C) →
      ‖Φ b - Φ a - (b - a) • Φ' a‖ ≤ C * (b - a) ^ 2 / 2) ∧
    (∀ M : ℕ, ∀ s h : ℝ, (M : ℝ) * (s * h ^ 2 / 2) = s * ((M : ℝ) * h) * h / 2) :=
  clause30_endpoint

/-- **The integral-form (Peano-kernel) remainder of the source's Lemma 11.**

The remainder of the first-order Taylor expansion is *exactly* the integral of
the second derivative against the Peano kernel `b - y`, for an arbitrary real
normed space — hence in particular for the source's matrix-valued integrand —
and its norm is at most `C · h² / 2` with the sharp second-order Taylor
constant. -/
example (Φ Φ' Φ'' : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ) (C : ℝ) (hab : a ≤ b)
    (h₁ : ∀ x ∈ Set.uIcc a b, HasDerivAt Φ (Φ' x) x)
    (h₂ : ∀ x ∈ Set.uIcc a b, HasDerivAt Φ' (Φ'' x) x)
    (hc : ContinuousOn Φ' (Set.uIcc a b))
    (hc' : ContinuousOn Φ'' (Set.uIcc a b))
    (hC : ∀ x ∈ Set.uIcc a b, ‖Φ'' x‖ ≤ C) :
    Φ b - Φ a - (b - a) • Φ' a = ∫ y in a..b, (b - y) • Φ'' y ∧
      ‖Φ b - Φ a - (b - a) • Φ' a‖ ≤ C * (b - a) ^ 2 / 2 := by
  refine ⟨lchs30_peano_remainder_matrix Φ Φ' Φ'' a b h₁ h₂ hc hc',
    lchs30_peano_remainder_norm_matrix Φ Φ' Φ'' a b C hab h₁ h₂ hc hc' hC⟩

/-- The discretization of the source's Lemma 13/14 is charged exactly like the
composite rule, and the composite remainder gains one power of the cell
width. -/
example : (∀ (Q M : ℕ) (K : ℕ) (node weight : Fin Q → ℝ) (κ : ℝ → ℂ),
      ∀ m : Fin M, ∀ q : Fin Q,
        sourceCellCoefficient K node weight κ m q = compositeCoefficients K node weight κ m q) ∧
    (∀ (Q M : ℕ) (K : ℕ) (node weight : Fin Q → ℝ) (κ : ℝ → ℂ),
      sourceCoefficientMass M K node weight κ = compositeCoefficientMass M K node weight κ) ∧
    (∀ Q M : ℕ, ∀ c s h : ℝ,
      lchs30CompositeRemainder Q M c s h = c * s * ((M : ℝ) * h) * h ^ (2 * Q)) := by
  constructor
  · intro Q M K node weight κ m q
    exact Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_discrete_source_uses_composite_rule K node weight κ m q
  · constructor
    · intro Q M K node weight κ
      exact Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_discrete_source_mass_is_composite_mass K node weight κ
    · intro Q M c s h
      exact Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause30_composite_remainder_power Q M c s h

/-- **Endpoint of the clause-31 contract** in the refined layer. -/
example : (∀ M Q : ℕ, loadingCount M Q = M * Q) ∧
    (∀ ε : ℝ, loadingBits ε = Nat.ceil (Real.log (1 / ε) / Real.log 2) + 1) ∧
    (∀ (Q M : ℕ) (K : ℕ) (node weight : Fin Q → ℝ) (κ : ℝ → ℂ),
      1 ≤ amplificationRounds M K node weight κ) ∧
    (∀ (Q M : ℕ) (K : ℕ) (node weight : Fin Q → ℝ) (κ : ℝ → ℂ),
      0 < compositeCoefficientL2 M K node weight κ →
        (amplificationRounds M K node weight κ : ℝ)
          ≤ compositeCoefficientMass M K node weight κ /
            compositeCoefficientL2 M K node weight κ + 1) ∧
    (∀ (β T Λ : ℝ) (K : ℕ) (ε : ℝ) (rounds shots : ℕ),
      (lchs31NearOptimalLedger β T Λ K ε rounds shots).loadedPairs =
        (lchs31NearOptimalLedger β T Λ K ε rounds shots).cells *
          (lchs31NearOptimalLedger β T Λ K ε rounds shots).nodesPerCell ∧
      lchs31TotalCost (lchs31NearOptimalLedger β T Λ K ε rounds shots) =
        (lchs31NearOptimalLedger β T Λ K ε rounds shots).loadedPairs + rounds + shots) ∧
    (∀ (β T Λ : ℝ) (K : ℕ) (ε : ℝ) (rounds shots : ℕ),
      (lchs31NearOptimalLedger β T Λ K ε rounds shots).nodesPerCell =
          compositeNodeCount β K ε ∧
        (lchs31NearOptimalLedger β T Λ K ε rounds shots).loadingBits =
          Nat.ceil (Real.log (1 / ε) / Real.log 2) + 1) ∧
    (∀ β K ε : ℝ, compositeNodeCount β K ε ≤
      1 + Nat.ceil (Real.log ((8 / (3 * Qatlib.Concepts.LchsSimulation.Kernel.highKernelC β)) * K / ε) / Real.log 4)) :=
  clause31_endpoint

/-- The full-parameter near-optimal cost ledger of one high-precision LCHS
evaluation, and its polylogarithmic precision dependence. -/
example (β T Λ : ℝ) (K : ℕ) (ε : ℝ) (rounds shots : ℕ) :
    (lchs31NearOptimalLedger β T Λ K ε rounds shots).loadedPairs =
        (lchs31NearOptimalLedger β T Λ K ε rounds shots).cells *
          (lchs31NearOptimalLedger β T Λ K ε rounds shots).nodesPerCell ∧
      (lchs31NearOptimalLedger β T Λ K ε rounds shots).loadingBits = loadingBits ε ∧
      lchs31TotalCost (lchs31NearOptimalLedger β T Λ K ε rounds shots) =
        (lchs31NearOptimalLedger β T Λ K ε rounds shots).loadedPairs + rounds + shots ∧
      (lchs31NearOptimalLedger β T Λ K ε rounds shots).nodesPerCell =
          compositeNodeCount β K ε ∧
      (lchs31NearOptimalLedger β T Λ K ε rounds shots).loadingBits =
        Nat.ceil (Real.log (1 / ε) / Real.log 2) + 1 :=
  ⟨(Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause31_near_optimal_ledger_reconciliation β T Λ K ε rounds shots).1,
    (Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause31_near_optimal_ledger_reconciliation β T Λ K ε rounds shots).2.1,
    (Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause31_near_optimal_ledger_reconciliation β T Λ K ε rounds shots).2.2,
    (Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause31_near_optimal_polylog_precision β T Λ K ε rounds shots).1,
    (Qatlib.Concepts.RandCompile.ChannelBudget.HighPrecisionLchsRefined.clause31_near_optimal_polylog_precision β T Λ K ε rounds shots).2⟩

/-- **Endpoint of the clause-32 contract** in the refined layer. -/
example : (∀ (δ : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ), 0 ≤ δ →
      ‖A‖ ≤ 1 + δ → ‖B‖ ≤ 1 + δ → ‖A * B‖ ≤ (1 + δ) ^ 2) ∧
    (∀ (δ : ℝ) (l : List (Matrix (Fin 2) (Fin 2) ℂ)), 0 ≤ δ → l ≠ [] →
      (∀ A ∈ l, ‖A‖ ≤ 1 + δ) → ‖l.prod‖ ≤ (1 + δ) ^ l.length) ∧
    (∀ (n : ℕ) (δ : ℝ), 0 ≤ δ → (1 + δ) ^ n - 1 ≤ n * δ * (1 + δ) ^ n) ∧
    (∀ M Q : ℕ, loadingCount M Q = M * Q) :=
  clause32_endpoint

end QatlibTests.HighPrecisionLchsCompletionRegression
