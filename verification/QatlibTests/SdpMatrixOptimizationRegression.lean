/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.SDPBrandao16.MainResults

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.SdpDuality.ConeSeparation
open Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G7
open Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9
open Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledStep
open Qatlib.Concepts.SdpDuality.ConeSeparation.SamplerTree
open Qatlib.Concepts.SdpDuality.ConeSeparation.Step2Search
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SdpMmwSolver.OracleError
open Qatlib.Papers.SDPBrandao16.MainResults
open Qatlib.Papers.SDPBrandao16.MainResults.alphaBisectShell
open Qatlib.Papers.SDPBrandao16.MainResults.sdpRunLedger

/-!
# Strict consumer for the matrix optimization construction

This is the strict regression for the matrix-SDP construction.  It
exercises the published endpoints on *concrete* finite inputs:

* a two-coordinate cost vector and round vector, used for the two width
  conventions — the source's `Eq. (56)` quantum width budget and the current
  `≤ α` budget — and for the degenerate all-zero round;
* a one-coordinate executed Step-2 search, used for the sparsification /
  approximate Gibbs / expectation error ledger and for the output event;
* a four-leaf fair-bit choice list over two components, used for the actual
  sampling process that produces `p` from the convex combination of the `q`
  samples, and for its measured fair-bit cost;
* a two-call `α` bisection shell, used for the complete run's sparse query and
  time account;
* a two-step compiled run, used for the complete cost ledger of the run.

Every statement below is a *consumer* of the construction theorems: it reuses
the published FQNs and checks the concrete behaviour, it does not restate the
construction.
-/

namespace Qatlib.SdpMatrixOptimizationRegression

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option autoImplicit false

/-! ## §1 Concrete inputs -/

/-- The two-coordinate cost vector: the first coordinate costs one, the second
costs two. -/
def costTwo : Fin 2 → ℝ := fun i => if i = 0 then 1 else 2

/-- The two-coordinate round vector: the first coordinate takes one unit, the
second none. -/
def roundTwo : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

/-- The degenerate round vector: no coordinate takes anything. -/
def roundZero : Fin 2 → ℝ := fun _ => 0

/-- The one-coordinate cost vector. -/
def costOne : Fin 1 → ℝ := fun _ => 1

/-- The one-coordinate round vector that pays `α(1+2Rε) = 3/2`. -/
noncomputable def roundThreeHalves : Fin 1 → ℝ := fun _ => 3 / 2

/-- The single constraint matrix of the sample search: the identity of the
one-dimensional register. -/
def sampleSearchA : Fin 1 → Operator 1 := fun _ => 1

/-- The single objective matrix of the sample search. -/
def sampleSearchCv : Operator 1 := 1

/-- The state of the sample search: the identity of the one-dimensional
register, which is a density operator. -/
def sampleSearchρ : Operator 1 := 1

/-- The executed Step-2 search: one candidate, one draw per cell, one
observation per draw, one sparsification index.  Every recorded quantity is
one, so the sample concentrates exactly. -/
def sampleSearch : Step2Search 1 1 1 1 1 1 where
  law := fun _ _ => 1
  draws := fun _ _ _ => 0
  measA := fun _ _ _ _ => 1
  measC := fun _ _ _ => 1
  idx := fun _ _ _ => 0

/-- A four-leaf fair-bit choice list over two components: the first component
takes three leaves, the second one. -/
def choiceLeaves : List (Fin 2) := [0, 0, 0, 1]

/-- The two component samplers of the sample mixture: the first component is
the point mass at the first coordinate, the second at the second. -/
def componentTrees : Fin 2 → SamplerTree (Fin 2)
  | 0 => SamplerTree.emit 0
  | 1 => SamplerTree.emit 1

/-- A two-call `α` bisection shell: the first call tries `α = 1` and runs two
inner rounds, the second tries `α = 1/2` and runs three.  Each call is charged
`1/100` of failure mass and `1/10` of error mass. -/
noncomputable def sampleShell : alphaBisectShell where
  calls := [ { α := 1, rounds := 2, failMass := 1 / 100, errorMass := 1 / 10 }
           , { α := 1 / 2, rounds := 3, failMass := 1 / 100, errorMass := 1 / 10 } ]
  failMass := 1 / 50
  errorMass := 1 / 5

/-- The cost of one inner round of the sample run. -/
def sampleRoundCost : sdpRoundCost where
  inputAccesses := 10
  prepGates := 20
  estimateGates := 30
  baseGates := 40
  bitTime := 50
  fairBits := 2
  peakSpace := 7

/-- One concrete controlled access: the `(0,0)` entry query of the single
constraint matrix of the sample search. -/
def sampleQuery : QueryDesc := .entry 1 1 sampleSearchA 0 0 0

/-- The matrix-exponential step of the sample compiled run. -/
def sampleStep1 : Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledStep :=
  .matrixExp [sampleQuery] { queries := 2, gates := 3, bitTime := 5, peakSpace := 4 }

/-- The random-rejection step of the sample compiled run. -/
def sampleStep2 : Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledStep :=
  .rejection [] { queries := 1, gates := 1, bitTime := 2, peakSpace := 7 }

/-- The sample compiled run: the two steps above, in execution order. -/
def sampleSteps : List Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledStep := [sampleStep1, sampleStep2]

/-! ## §2 The two width conventions on the same run -/

/-- **The current budget holds on the concrete round.**  The round pays
`1` against the two-coordinate cost vector, so it is inside the current
`≤ α` budget with `α = 1`. -/
theorem sample_exact_budget : exactWidthBudget costTwo roundTwo 1 := by
  norm_num [exactWidthBudget, costTwo, roundTwo, Fin.sum_univ_two]

/-- **The quantum budget holds on the same round.**  The same round pays
`1`, which is inside the source's `Eq. (56)` budget `α(1+2Rε) = 3/2` with
`R = 1` and `ε = 1/4`. -/
theorem sample_quantum_budget : quantumWidthBudget costTwo roundTwo 1 1 (1 / 4) := by
  norm_num [quantumWidthBudget, costTwo, roundTwo, Fin.sum_univ_two]

/-- **The error connection on the concrete numbers.**  The two budgets
differ by exactly the quantum slack `2αRε = 1/2`. -/
theorem sample_gap :
    (1 : ℝ) * (1 + 2 * 1 * (1 / 4)) - 1 = 2 * (1 : ℝ) * 1 * (1 / 4) := by
  norm_num

/-- **The transport on the concrete round.**  The current budget implies
the quantum budget, so the same run is accepted under either reading of the
width. -/
theorem sample_transport : quantumWidthBudget costTwo roundTwo 1 1 (1 / 4) :=
  Qatlib.Papers.SDPBrandao16.MainResults.clause29_exact_implies_quantum costTwo roundTwo 1 1 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) sample_exact_budget

/-- **The degenerate branch.**  A round that pays nothing is inside both
budgets, and the quantum slack is still exactly `2αRε`. -/
theorem degenerate_round :
    exactWidthBudget costTwo roundZero 1 ∧
    quantumWidthBudget costTwo roundZero 1 1 (1 / 4) ∧
    (1 : ℝ) * (1 + 2 * 1 * (1 / 4)) - 1 = 2 * (1 : ℝ) * 1 * (1 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [exactWidthBudget, costTwo, roundZero, Fin.sum_univ_two]
  · norm_num [quantumWidthBudget, costTwo, roundZero, Fin.sum_univ_two]
  · norm_num

/-- **The preserved boundary on a concrete round.**  A round that pays
`α(1+2Rε) = 3/2` is inside the `Eq. (56)` budget and *outside* the current
`≤ α` budget: the two conventions are not interchangeable in that direction,
so the current budget cannot be recovered from the quantum one. -/
theorem boundary_round :
    quantumWidthBudget costOne roundThreeHalves 1 1 (1 / 4) ∧
    ¬ exactWidthBudget costOne roundThreeHalves 1 := by
  constructor
  · norm_num [quantumWidthBudget, costOne, roundThreeHalves, Fin.sum_univ_one]
  · norm_num [exactWidthBudget, costOne, roundThreeHalves, Fin.sum_univ_one]

/-- **The sampled budget is the `Eq. (56)` budget at `ε = κ + ν`.**  On
the concrete numbers the published sampled width macro and the source's budget
are the same number. -/
theorem sample_sampled_bridge :
    sdpSampledWidthBudget (1 : ℝ) 1 (1 / 10) (1 / 100)
      = (1 : ℝ) * (1 + 2 * 1 * (1 / 10 + 1 / 100)) := by
  norm_num [Qatlib.Papers.SDPBrandao16.MainResults.clause29_sampled_budget_bridge]

/-! ## §3 The error ledger, the output event and the sampling process -/

/-- The unified good event of the sample search: the empirical cost mean
tracks the law mean exactly, the empirical payoff mean tracks the law mean
exactly, every per-index estimate tracks the true payoff exactly, the cell
estimate tracks the true cell payoff exactly, and the two scaled-payoff macros
coincide. -/
theorem sampleSearch_goodEvent (c : ℝ) :
    sampleSearch.goodEvent (fun _ => c) sampleSearchA sampleSearchCv sampleSearchρ
      (3 : ℝ) 1 (1 : ℝ) (1 / 1000) := by
  intro k N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [sampleSearch]
    norm_num
  · simp [sampleSearch, Step2Search.estA]
    norm_num
  · intro i
    simp [sampleSearch, sampleSearchA, sampleSearchρ]
    norm_num
  · simp [sampleSearch, Step2Search.estC, sampleSearchCv, sampleSearchρ]
    norm_num
  · have heq : sdpScaledSparsifiedPayoff 1 1 1 sampleSearchA sampleSearchCv (3 : ℝ)
          (Step2Search.gridMass 1 N) (sampleSearch.idx k N)
        = sourceScaledPayoff sampleSearchA sampleSearchCv (3 : ℝ)
            (sampleSearch.roundVector 1 k N) := by
      unfold sdpScaledSparsifiedPayoff sourceScaledPayoff Step2Search.roundVector
      simp only [sampleSearch, sampleSearchA, Fin.sum_univ_one, Nat.cast_one, inv_one,
        one_smul, mul_one]
    rw [heq, sub_self, norm_zero]
    norm_num

/-- **The error ledger of the executed round.**  On the good event the
sparsification error is at most `ν`, the approximate-Gibbs error at most
`κ + ν`, the total expectation error at most `m (κ + ν)`, and the cost error
at most `R (κ + ν)`. -/
theorem sample_error_bounds :
    (step2RoundLedger sampleSearch (fun _ => (1 : ℝ)) sampleSearchA sampleSearchCv
        sampleSearchρ (3 : ℝ) 1 (1 : ℝ) (1 / 1000) (0 : Fin 1) (0 : Fin 1)).sparsifyError
          ≤ (1 / 1000 : ℝ) ∧
    (step2RoundLedger sampleSearch (fun _ => (1 : ℝ)) sampleSearchA sampleSearchCv
        sampleSearchρ (3 : ℝ) 1 (1 : ℝ) (1 / 1000) (0 : Fin 1) (0 : Fin 1)).gibbsError
          ≤ 1 + 1 / 1000 ∧
    (step2RoundLedger sampleSearch (fun _ => (1 : ℝ)) sampleSearchA sampleSearchCv
        sampleSearchρ (3 : ℝ) 1 (1 : ℝ) (1 / 1000) (0 : Fin 1) (0 : Fin 1)).expectError
          ≤ ((1 : ℕ) : ℝ) * (1 + 1 / 1000) ∧
    (step2RoundLedger sampleSearch (fun _ => (1 : ℝ)) sampleSearchA sampleSearchCv
        sampleSearchρ (3 : ℝ) 1 (1 : ℝ) (1 / 1000) (0 : Fin 1) (0 : Fin 1)).costError
          ≤ 1 * (1 + 1 / 1000) :=
  Qatlib.Papers.SDPBrandao16.MainResults.clause30_error_bounds sampleSearch (fun _ => (1 : ℝ)) sampleSearchA sampleSearchCv
    sampleSearchρ (3 : ℝ) 1 (1 : ℝ) (1 / 1000) (0 : Fin 1) (0 : Fin 1)
    (sampleSearch_goodEvent 1)

/-- **The output event of the executed round.**  The sample candidate is
**accepted** when the constraint costs one, and **rejected** when it costs ten:
the payoff test still passes but the width budget does not. -/
theorem sample_output_event :
    sampleSearch.accepts (fun _ => (1 : ℝ)) (3 : ℝ) (1 : ℝ) 1 (1 / 1000) (0 : Fin 1) (0 : Fin 1) ∧
    ¬ sampleSearch.accepts (fun _ => (10 : ℝ)) (3 : ℝ) (1 : ℝ) 1 (1 / 1000) (0 : Fin 1) (0 : Fin 1) := by
  constructor
  · norm_num [Step2Search.accepts, sampleSearch, Step2Search.estA, Step2Search.estC,
      Step2Search.gridMass, Fin.sum_univ_one]
  · norm_num [Step2Search.accepts, sampleSearch, Step2Search.estA, Step2Search.estC,
      Step2Search.gridMass, Fin.sum_univ_one]

/-- The law the sample mixture program produces: the convex combination of
the two component laws with the choice leaves' frequencies. -/
noncomputable def sampleMixtureLaw : Fin 2 → ℝ :=
  fun i => ∑ t, (countEq t choiceLeaves / (2 ^ 2 : ℝ)) * (componentTrees t).law i

/-- **The sampling process produces the convex combination.**  The
fair-bit program realises the law `3/4 · δ₀ + 1/4 · δ₁`, which is exactly the
convex combination of the two component laws with the leaf frequencies — the
`p` the source's convex-combination step produces from the `q` samples. -/
theorem sample_mixer :
    treeRealizes sampleMixtureLaw
      (SamplerTree.bind (listTree 2 choiceLeaves) componentTrees) ∧
    sampleMixtureLaw 0 = 3 / 4 ∧ sampleMixtureLaw 1 = 1 / 4 := by
  constructor
  · exact Qatlib.Papers.SDPBrandao16.MainResults.clause30_mixture_sampler 2 choiceLeaves componentTrees (by norm_num [choiceLeaves])
  · refine ⟨?_, ?_⟩
    · norm_num [sampleMixtureLaw, countEq, choiceLeaves, componentTrees, SamplerTree.law,
        Fin.sum_univ_two]
    · norm_num [sampleMixtureLaw, countEq, choiceLeaves, componentTrees, SamplerTree.law,
        Fin.sum_univ_two]

/-- **The measured cost of the sampling program.**  The choice tree flips
two fair bits on every path, the component samplers flip none, and the whole
program therefore flips at most two. -/
theorem sample_mixer_cost :
    (listTree 2 choiceLeaves).maxDepth = 2 ∧
    (∀ t, (componentTrees t).maxDepth = 0) ∧
    (SamplerTree.bind (listTree 2 choiceLeaves) componentTrees).maxDepth ≤ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact listTree_maxDepth 2 choiceLeaves (by norm_num [choiceLeaves])
  · intro t
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
      norm_num [componentTrees, SamplerTree.maxDepth]
  · exact Qatlib.Papers.SDPBrandao16.MainResults.clause30_mixture_cost 2 choiceLeaves componentTrees 0 (by
      intro t
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
        norm_num [componentTrees, SamplerTree.maxDepth])

/-- **The degenerate choice list.**  A choice list that puts every leaf on
one component produces the point mass on that component: the mixture program
is still exact, and its law is the convex combination with all the mass on the
first component. -/
theorem degenerate_mixer :
    treeRealizes (fun i => ∑ t, (countEq t [0, 0] / (2 ^ 1 : ℝ)) * (componentTrees t).law i)
      (SamplerTree.bind (listTree 1 [0, 0]) componentTrees) ∧
    (∑ t, (countEq t [0, 0] / (2 ^ 1 : ℝ)) * (componentTrees t).law 0) = 1 ∧
    (∑ t, (countEq t [0, 0] / (2 ^ 1 : ℝ)) * (componentTrees t).law 1) = 0 := by
  constructor
  · exact Qatlib.Papers.SDPBrandao16.MainResults.clause30_mixture_sampler 1 [0, 0] componentTrees (by norm_num)
  · refine ⟨?_, ?_⟩
    · norm_num [countEq, componentTrees, SamplerTree.law, Fin.sum_univ_two]
    · norm_num [countEq, componentTrees, SamplerTree.law, Fin.sum_univ_two]

/-- **The preserved boundary.**  The exact realisation of the source's
dual mixture law is impossible in general: the law of a finite fair-bit tree
is dyadic and the source's mixture law need not be. -/
theorem exact_realization_boundary :
    ¬ ∃ (choose : SamplerTree (Fin 2)),
        treeRealizes (dualMixtureLaw (0 : Fin 2) (1 : ℝ) Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.mu0 Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationExecutionRefutations.G9.q0) choose :=
  Qatlib.Papers.SDPBrandao16.MainResults.clause30_exact_realization_boundary

/-! ## §4 The `α` bisection shell and the complete run's account -/

/-- **The shell's rounds and budget.**  The two-call shell runs five inner
rounds in total and spends `1/50` of failure mass and `1/5` of error mass; the
shell's budget is respected and each call's allocation is dominated by the
shell's total. -/
theorem sample_shell :
    sampleShell.totalRounds = 5 ∧
    sampleShell.spentFail = 1 / 50 ∧
    sampleShell.spentError = 1 / 5 ∧
    (∀ c ∈ sampleShell.calls, c.failMass ≤ sampleShell.spentFail) ∧
    (∀ c ∈ sampleShell.calls, c.errorMass ≤ sampleShell.spentError) := by
  have h := Qatlib.Papers.SDPBrandao16.MainResults.clause31_shell_budget sampleShell
    (by intro c hc
        simp only [sampleShell, List.mem_cons] at hc
        rcases hc with h | h | h
        · subst h
          norm_num
        · subst h
          norm_num
        · exact absurd h (by simp))
    (by intro c hc
        simp only [sampleShell, List.mem_cons] at hc
        rcases hc with h | h | h
        · subst h
          norm_num
        · subst h
          norm_num
        · exact absurd h (by simp))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [alphaBisectShell.totalRounds, sampleShell]
  · norm_num [alphaBisectShell.spentFail, sampleShell]
  · norm_num [alphaBisectShell.spentError, sampleShell]
  · exact h.2.2.1
  · exact h.2.2.2

/-- **The complete run's sparse query and time account.**  Five inner
rounds of the sample round cost give fifty controlled accesses to the input
matrix, two hundred gates of preparation and estimation, two hundred base
gates, two hundred and fifty units of integer bit-time and ten fair bits; the
peak workspace is the peak of one round, because the rounds run
sequentially. -/
theorem sample_run_cost :
    (sdpFullRunCost.ofShell sampleShell sampleRoundCost).rounds = 5 ∧
    (sdpFullRunCost.ofShell sampleShell sampleRoundCost).calls = 2 ∧
    (sdpFullRunCost.ofShell sampleShell sampleRoundCost).inputAccesses = 50 ∧
    (sdpFullRunCost.ofShell sampleShell sampleRoundCost).prepGates = 100 ∧
    (sdpFullRunCost.ofShell sampleShell sampleRoundCost).estimateGates = 150 ∧
    (sdpFullRunCost.ofShell sampleShell sampleRoundCost).baseGates = 200 ∧
    (sdpFullRunCost.ofShell sampleShell sampleRoundCost).bitTime = 250 ∧
    (sdpFullRunCost.ofShell sampleShell sampleRoundCost).fairBits = 10 ∧
    (sdpFullRunCost.ofShell sampleShell sampleRoundCost).peakSpace = 7 :=
  Qatlib.Papers.SDPBrandao16.MainResults.clause31_run_cost_account sampleShell sampleRoundCost

/-- **The certificate's round count realises the source's `Eq. (72)`.**
The certificate is taken over at least `16 R ln(D)/(δη)` inner rounds. -/
theorem sample_rounds :
    16 * (1 : ℝ) * Real.log 2 / ((1 / 10 : ℝ) * (1 / 10 : ℝ))
      ≤ sdpDualCertRounds 2 1 (1 / 10) (1 / 10) :=
  Qatlib.Papers.SDPBrandao16.MainResults.clause31_cert_rounds_eq72 1 (1 / 10) (1 / 10) (by norm_num) (by norm_num)

/-- **The Lemma-2 scale reduction on the concrete instance.**  On the
rescaled instance the evaluated objective is the original objective divided by
`α`, and the rescaled premise gives the guarantee `α + δ`. -/
theorem sample_rescale :
    (∑ i : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) i * ((fun _ : Fin 1 => (1 : ℝ)) i / (1 : ℝ)))
      = (∑ i : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) i * (fun _ : Fin 1 => (1 : ℝ)) i) / (1 : ℝ) ∧
    (∑ i : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) i * (fun _ : Fin 1 => (1 : ℝ)) i)
      ≤ (1 : ℝ) + (1 / 10) := by
  constructor
  · exact Qatlib.Papers.SDPBrandao16.MainResults.clause31_rescale_objective 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1
  · exact Qatlib.Papers.SDPBrandao16.MainResults.clause31_rescale_additive 1 (fun _ : Fin 1 => (1 : ℝ)) 1 (1 / 10) (by norm_num)
      (fun _ : Fin 1 => (1 : ℝ)) (by norm_num)

/-- **The Lemma-2 lift on the concrete instance.**  The rescaled instance
is the original instance with one extra cost coefficient `R + 1 = 2`. -/
theorem sample_lemma2_lift :
    ∃ (liftedB : Fin 2 → ℝ),
      (∀ i, 1 ≤ liftedB i) ∧
      liftedB (Fin.last 1) = (1 : ℝ) + 1 ∧
      (∀ i : Fin 1, liftedB i.castSucc = (fun _ : Fin 1 => (1 : ℝ)) i) := by
  obtain ⟨liftedB, h1, h2, h3⟩ :=
    Qatlib.Papers.SDPBrandao16.MainResults.clause31_lemma2_lift (m := 1) (fun _ : Fin 1 => (1 : ℝ)) 1 1 1 (1 / 10) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro i; norm_num)
  exact ⟨liftedB, h1, h2, h3⟩

/-! ## §5 The complete cost ledger of the run -/

/-- **The ledger accounts the five resources separately.**  The backend's
own queries, gates and integer bit-time are carried unchanged, the SDP
carriers are charged for the five inner rounds that were actually run, the
peak workspace is the maximum of the two peaks, and the output sampler's fair
bits are added to the backend's fair bits. -/
theorem sample_ledger :
    (sdpRunLedger.ofCompiled sampleSteps 1 10 20 30 50 7 5 3).totalBitTime
        = (Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledRun.cost sampleSteps).bitTime
          + 50 * 5 ∧
    (sdpRunLedger.ofCompiled sampleSteps 1 10 20 30 50 7 5 3).totalGates
        = (Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledRun.cost sampleSteps).gates
          + (20 + 30) * 5 ∧
    (sdpRunLedger.ofCompiled sampleSteps 1 10 20 30 50 7 5 3).totalQueries
        = (Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledRun.cost sampleSteps).queries
          + 10 * 5 ∧
    (sdpRunLedger.ofCompiled sampleSteps 1 10 20 30 50 7 5 3).peakSpace
        = max (Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledRun.cost sampleSteps).peakSpace 7 ∧
    (sdpRunLedger.ofCompiled sampleSteps 1 10 20 30 50 7 5 3).totalFairBits = 1 + 3 :=
  Qatlib.Papers.SDPBrandao16.MainResults.clause32_ledger_account sampleSteps 1 10 20 30 50 7 5 3

/-- **The concrete numbers of the ledger.**  The compiled run costs seven
units of integer bit-time, four gates and three queries, with a peak workspace
of seven; the SDP carriers add two hundred and fifty units of bit-time, two
hundred and fifty gates and fifty queries. -/
theorem sample_ledger_numbers :
    (Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledRun.cost sampleSteps).bitTime = 7 ∧
    (Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledRun.cost sampleSteps).gates = 4 ∧
    (Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledRun.cost sampleSteps).queries = 3 ∧
    (Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledRun.cost sampleSteps).peakSpace = 7 ∧
    (sdpRunLedger.ofCompiled sampleSteps 1 10 20 30 50 7 5 3).totalBitTime = 7 + 250 ∧
    (sdpRunLedger.ofCompiled sampleSteps 1 10 20 30 50 7 5 3).totalGates = 4 + 250 ∧
    (sdpRunLedger.ofCompiled sampleSteps 1 10 20 30 50 7 5 3).totalQueries = 3 + 50 ∧
    (sdpRunLedger.ofCompiled sampleSteps 1 10 20 30 50 7 5 3).peakSpace = 7 ∧
    (sdpRunLedger.ofCompiled sampleSteps 1 10 20 30 50 7 5 3).totalFairBits = 4 := by
  norm_num [sdpRunLedger.ofCompiled, Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledRun.cost,
    Qatlib.Concepts.SdpDuality.ConeSeparation.MmwCompiledStep.cost, sampleSteps, sampleStep1,
    sampleStep2, sdpRunLedger.ofCompiled, sdpRunLedger.totalBitTime, sdpRunLedger.totalGates,
    sdpRunLedger.totalQueries, sdpRunLedger.peakSpace, sdpRunLedger.totalFairBits]

/-- **The input-access carrier is charged against the public input.**
The ten controlled accesses of one inner round are inside the sparse input
length of the sample instance, and the sparse input length is part of the
public input the run reads. -/
theorem sample_input_bound :
    (10 : ℕ) ≤ sparseInputLength 1 1 1 8 ∧
    (10 : ℕ) ≤ totalInputLength 1 1 1 8 (fun _ => (1 : ℚ)) 1 ∧
    (10 : ℕ) ≤ totalInputLength 1 1 1 8 (fun _ => (1 : ℚ)) 1 := by
  have h := Qatlib.Papers.SDPBrandao16.MainResults.clause32_input_access_bound 1 1 1 8 (fun _ => (1 : ℚ)) 1 10 (by
    norm_num [sparseInputLength])
  refine ⟨by norm_num [sparseInputLength], ?_, h⟩
  norm_num [totalInputLength, sparseInputLength]
  omega

/-- **The fixed gate set of the sample run.**  Every compiled step is
charged to one of the five fixed primitives, so no other gate enters the
account. -/
theorem sample_fixed_gates :
    ∀ s ∈ sampleSteps, s.gateKind ∈ Qatlib.Concepts.SdpDuality.ConeSeparation.MmwGateSet.all :=
  Qatlib.Papers.SDPBrandao16.MainResults.clause32_fixed_gates sampleSteps
    (Qatlib.Concepts.SdpDuality.ConeSeparation.clause28_fixed_gates sampleSteps)

end Qatlib.SdpMatrixOptimizationRegression
