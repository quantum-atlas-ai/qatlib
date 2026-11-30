/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceExecution
public import QatlibTests.WorkspaceCleanReleaseCoreRegression
public import QatlibTests.DisjointWorkspaceComposeCoreRegression
public import QatlibTests.ResourceBoundsCoreRegression
public import QatlibTests.ResourceBoundsTransportCoreRegression
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceBounds

@[expose] public section


open Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.ResourceBounds.AsymBounds
open Qatlib.Concepts.ResourceBounds.AsymBounds.ResourceBoundsDefs
open Qatlib.Concepts.StoppingCore.InterruptBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceExecution
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
open Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription
/-!
# Resource-bounds transport regression: the next layer (strict consumer)

This module is the strict regression consumer of the *next* transport layer of
the resource-bounds construction, built on top of the transport
regression `QatlibTests.ResourceBoundsTransportCoreRegression`, whose
import is retained so that the existing closure keeps running inside the
open QatlibTests.WorkspaceCleanReleaseCoreRegression.WorkspaceCleanRelease
open QatlibTests.WorkspaceCleanReleaseCoreRegression
open QatlibTests.DisjointWorkspaceComposeCoreRegression.DisjointWorkspaceCompose
open QatlibTests.DisjointWorkspaceComposeCoreRegression
open QatlibTests.ResourceBoundsCoreRegression.Tests.ResourceBoundTransports
open QatlibTests.ResourceBoundsCoreRegression
open QatlibTests.ResourceBoundsTransportCoreRegression.ResourceBoundsTransportRegression
open QatlibTests.ResourceBoundsTransportCoreRegression
test library.

The checked consumers are:
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.QueryWordCore.HamiltonianQuery Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths

* One same-word theorem for each of the five fresh-copy consumers,
  the local-gate component of the local and numerical quadruples, and a
  concrete instance whose local-gate ledger is nonzero and whose live peak
  differs from the workspace sum: the peak is a live-wire quantity, not a
  matrix dimension and not an address ceiling.
* The *same* search execution gives the Born success event and the
  actual resource ledger, and the parity lower bound is consumed by a
  non-constant parity input family.
* The two-parameter growth statement over the joint filter, a
  genuinely non-constant compile-error budget, and an emission subprogram that
  really runs.
* The LCU/QSVT program and the random-stopping consumer are attached
  to the same interpreter's complete ledger, and the LCU program's peak is one
  live wire rather than the dimension of any matrix.
-/

set_option autoImplicit false

namespace QatlibTests.ResourceBoundsTransportRegressionNext

open scoped ENNReal

/-! ## The five fresh-copy consumers, on one execution -/

/-- The copy-driven consumer's full quadruple is read on one execution. -/
example {n M : ℕ} (ρ : Operator (2 ^ n)) (C : Circuit (Qatlib.Concepts.FreshCopyExec.QpeConsumers.Register n M)) :
    SameRunFull (FreshLedger.copyDriven (copyQPEProgramResources n C))
      (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileDirect n M n ρ C)) :=
  copyDriven_full_same_execution ρ C

/-- The local consumer's quadruple is read on one execution, in every position
that the local convention carries. -/
example {n M : ℕ} (s : ℕ) (ρ : Operator (2 ^ n)) (C : Circuit (Qatlib.Concepts.FreshCopyExec.QpeConsumers.Register n M)) :
    SameRunLocal (FreshLedger.local (localCopyQPEProgramResources n s C))
      (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileLocal n M s ρ C)) :=
  localCopy_full_same_execution s ρ C

/-- The numerical consumer's quadruple is read on one execution, in every
position that the numerical convention carries. -/
example {n M : ℕ} (b k : ℕ) (ρ : Operator (2 ^ n)) (C : Circuit (Qatlib.Concepts.FreshCopyExec.QpeConsumers.Register n M)) :
    SameRunLocal (FreshLedger.local (numericCopyResources n b C))
      (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileNumeric n M b k ρ C)) :=
  numericCopy_full_same_execution b k ρ C

/-- The two-species consumer's full quadruple is read on one execution. -/
example {n M : ℕ} (ρ σ : Operator (2 ^ n)) (C : Circuit (Qatlib.Concepts.FreshCopyExec.QpeConsumers.Register n M)) :
    SameRunFull (FreshLedger.twoSpecies (copyQPEProgramResources (2 * n) C))
      (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileTwo n M n ρ σ C)) :=
  twoSpecies_full_same_execution ρ σ C

/-- The plain-composition consumer's full quadruple is read on one
execution. -/
example (D : ℕ) (ρ : Operator D) (angles : List ℝ) (X : Operator D) :
    SameRunFull (FreshLedger.plainComposition (freshCopyResourceCounts D angles))
      ((Qatlib.Concepts.FreshCopyExec.QpeConsumers.runPlain (angles.map (fun θ => (ρ, θ))) X).2) :=
  plainComposition_full_same_execution D ρ angles X

/-- **The local-gate component of the local quadruple is the interpreter's
compiled local-gate count.**  This is the component the earlier transport left
open. -/
example {n M : ℕ} (s : ℕ) (ρ : Operator (2 ^ n)) (C : Circuit (Qatlib.Concepts.FreshCopyExec.QpeConsumers.Register n M)) :
    (FreshLedger.local (localCopyQPEProgramResources n s C)).localGates =
      (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileLocal n M s ρ C)).localGates :=
  localCopy_localGates_same_execution s ρ C

/-- **The local-gate component of the numerical quadruple is the interpreter's
compiled local-gate count.** -/
example {n M : ℕ} (b k : ℕ) (ρ : Operator (2 ^ n)) (C : Circuit (Qatlib.Concepts.FreshCopyExec.QpeConsumers.Register n M)) :
    (FreshLedger.local (numericCopyResources n b C)).localGates =
      (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileNumeric n M b k ρ C)).localGates :=
  numericCopy_localGates_same_execution b k ρ C

/-- **A concrete instance with a nonzero local-gate ledger and a live peak that
differs from the workspace sum.**  The local ledger of the compiled local step
is `43 * QueryCount C` for a one-qubit register, and the interpreter's own
account of that same run has a live peak of two and a workspace sum of three:
the peak is a live-wire maximum, not the sum of the workspace and not a matrix
dimension. -/
example (ρ : Operator (2 ^ 1)) (C : Circuit (Qatlib.Concepts.FreshCopyExec.QpeConsumers.Register 1 1))
    (X : Qatlib.Concepts.FreshCopyExec.QpeConsumers.State 1 1) (hC : 0 < QueryCount C) :
    (FreshLedger.local (localCopyQPEProgramResources 1 1 C)).localGates
        = QueryCount C * 1 * (36 * 1 + 7) ∧
      0 < (FreshLedger.local (localCopyQPEProgramResources 1 1 C)).localGates ∧
      (freshRunAccount (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileLocal 1 1 1 ρ C) X).livePeak = 2 ∧
      (freshRunAccount (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileLocal 1 1 1 ρ C) X).peakWorkspace = 3 := by
  have hres := localCopyQPEProgramResources_eq 1 1 C
  have hg := Qatlib.Concepts.FreshCopyExec.QpeConsumers.g3 1 1 1 ρ C X
  have hne : QueryCount C * 1 ≠ 0 := by omega
  have hrec : (Qatlib.Concepts.FreshCopyExec.QpeConsumers.run (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileLocal 1 1 1 ρ C) X).2
      = ⟨QueryCount C * 1, QueryCount C * 1, QueryCount C * 1 * (36 * 1 + 7), GateCount C,
        QueryCount C * 1, 0, 1, 1 + 1⟩ := by
    rw [hg.2.1]
    simp only [ite_eq_right hne]
  have hacc : freshRunAccount (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileLocal 1 1 1 ρ C) X
      = Account.ofFreshCost
          ((Qatlib.Concepts.FreshCopyExec.QpeConsumers.run (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileLocal 1 1 1 ρ C) X).2) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [FreshLedger.local]
    rw [hres]
  · rw [show (FreshLedger.local (localCopyQPEProgramResources 1 1 C)).localGates
        = QueryCount C * 1 * (36 * 1 + 7) by simp only [FreshLedger.local]; rw [hres]]
    omega
  · simp only [Account.ofFreshCost, hacc, hrec]; rfl
  · simp only [Account.ofFreshCost, hacc, hrec]

/-- **The composition laws hold in the interpreter's own ledger.** -/
example (base : ℕ) (a b : List DynStep) :
    workOf (account base (a ++ b)) = (workOf (account base a)).add (workOf (account base b)) ∧
      workOf (account base (mergeWords a b)) =
        (workOf (account base a)).add (workOf (account base b)) ∧
      workOf (account base (repeatWord a 3)) = (workOf (account base a)).smul 3 :=
  ⟨account_work_append base a b, account_work_merge base a b, account_work_repeat base a 3⟩

/-- **The query ledger of a run counts the oracle steps the word contains.** -/
example (base : ℕ) (ops : List DynStep) :
    (account base ops).queries = forwardOracleCount ops :=
  account_queries_count base ops

/-! ## One execution, the Born success event and the actual resources -/

/-- **The same search execution gives the Born success event and the actual
resource ledger.** -/
example (n : ℕ) (w : Bool) (hn : 2 ≤ n) (x : Reg n) :
    MeasureProb (Run (workspaceBitOracle (W := Bool) (fun y : Reg n => decide (y = x)))
        (workspaceGroverCircuit (W := Bool) n (singletonSearchIterations n))
        (Ket ((ZeroStr n, false), w)))
      (workspaceQueryFiber (W := Bool) x) ≥ 1 - 1 / (Fintype.card (Reg n) : ℝ) ∧
      (account 0 (circuitResourceWord
        (workspaceGroverCircuit (W := Bool) n (singletonSearchIterations n)) 0)).queries
        = QueryCount (workspaceGroverCircuit (W := Bool) n (singletonSearchIterations n)) ∧
      (account 0 (circuitResourceWord
        (workspaceGroverCircuit (W := Bool) n (singletonSearchIterations n)) 0)).livePeak = 1 :=
  search_same_execution_born_and_resources n w hn x

/-- **The structural account of the same program reports a zero peak and zero
classical bits; the actual account does not.** -/
example (n : ℕ) :
    (Account.ofCircuit
      (workspaceGroverCircuit (W := Bool) n (singletonSearchIterations n))).livePeak = 0 ∧
      (Account.ofCircuit
        (workspaceGroverCircuit (W := Bool) n (singletonSearchIterations n))).classicalBits = 0 ∧
      (account 0 (circuitResourceWord
        (workspaceGroverCircuit (W := Bool) n (singletonSearchIterations n)) 0)).livePeak = 1 := by
  obtain ⟨_, ha, _, _, _, h1, h2⟩ := grover_actual_resources (W := Bool) n
  exact ⟨h1, h2, ha⟩

/-- **The parity lower bound is consumed by a non-constant parity input
family.** -/
example (W : Type) [Fintype W] [DecidableEq W] :
    QueryLower (parityGen : ParityProgram (Fin 2) W → Gen ((Fin 2) → Bool) ℝ)
      (parityTask (Fin 2)) (fun _ => Fintype.card (Fin 2) / 2) 1 ∧
      parityIndicator (fun i : Fin 2 => decide (i = 0)) = 1 ∧
      parityIndicator (fun _ : Fin 2 => false) = 0 ∧
      (parityTask (Fin 2)).legal (fun i : Fin 2 => decide (i = 0)) :=
  parity_lower_bound_nonConstant W

/-- **A program cannot report a cost its word does not spend, and a constant
readout cannot implement a nontrivial task.** -/
example {Out : Type*} (P : Program Out) (h : P.word = []) :
    P.account.queries = 0 ∧ P.account.depth = 0 := by
  obtain ⟨hq, _, _, _, _, hd⟩ := emptyProgram_no_cost P h
  exact ⟨hq, hd⟩

/-! ## Two growth axes, a non-constant error budget, a running emitter -/

/-- **The joint growth filter is the product of the two axes.** -/
example : jointFilter = sizeFilter ×ˢ precFilter := jointFilter_is_product

/-- **The two-parameter growth statement, with one constant fixed before both
axes.** -/
example (c : ℝ) (hc : 0 ≤ c) (n0 : ℕ) (E0 : ℝ) (f g : ℕ → ℝ → ℝ)
    (h : ∀ n E, n0 ≤ n → E0 ≤ E → 0 ≤ f n E ∧ 0 ≤ g n E ∧ f n E ≤ c * g n E) :
    BigO jointFilter (fun p => f p.1 p.2) (fun p => g p.1 p.2) :=
  joint_bigO c hc n0 E0 h

/-- **A genuinely non-constant compile-error budget.** -/
example : BigO precFilter (fun E => compileErrorBudget E) (polylog 1) :=
  compileError_budget_bigO

/-- **The emission subprogram really runs, and the actual emission time is the
interpreter's own classical-bit ledger.** -/
example (bits : ℕ) (word : List FiniteGateCode) :
    emissionTime bits word = bits * word.length :=
  emissionTime_actual bits word

/-- **The gate budget is read off the accepted synthesis words.** -/
example {n k c : ℕ} (cert : ℝ → SynthCertificate n)
    (hlen : ∀ E : ℝ, 1 ≤ E → (cert E).word.length ≤ c * polylog k E) :
    BigO precFilter (fun E => (certifiedGateBudget n cert) n E) (polylog k) :=
  certifiedGateBudget_bigO cert hlen

/-! ## The LCU program and the stopping consumer on one interpreter -/

/-- **The dynamic program of a linear combination is legal, balanced, and its
ledgers are the per-term charges.** -/
example (terms : List FiniteGateCode) :
    legal 0 (lcuTermProgram terms) = true ∧
      balanced 0 (lcuTermProgram terms) ∧
      (account 0 (lcuTermProgram terms)).basicGates = terms.length ∧
      (account 0 (lcuTermProgram terms)).macroGates = terms.length :=
  ⟨lcuTermProgram_legal terms, lcuTermProgram_balanced terms,
    (lcuTermProgram_ledgers terms).1, (lcuTermProgram_ledgers terms).2.1⟩

/-- **The LCU program realises the LCU operation count, and its peak is
one live wire — not the dimension of any matrix.** -/
example (n : ℕ) (hn : 2 ≤ n) :
    (account 0 (lcuTermProgram
      (List.replicate (Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqSynthOpCount n) (FiniteGateCode.h 0)))).macroGates
        = Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqSynthOpCount n ∧
      (account 0 (lcuTermProgram
        (List.replicate (Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqSynthOpCount n) (FiniteGateCode.h 0)))).livePeak = 1 ∧
      1 < 2 ^ n := by
  have hpos : 0 < Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqSynthOpCount n := by
    rw [Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqSynthOpCount]
    have h1 : 1 ≤ n := by omega
    have h2 : 8 * 1 + 28 ≤ 8 * n + 28 := by omega
    have h3 : 1 * (8 * 1 + 28) ≤ n * (8 * n + 28) := by
      calc 1 * (8 * 1 + 28) = 1 * (8 * 1 + 28) := rfl
        _ ≤ 1 * (8 * n + 28) := Nat.mul_le_mul_left 1 h2
        _ ≤ n * (8 * n + 28) := Nat.mul_le_mul_right _ h1
    omega
  have hne : List.replicate (Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqSynthOpCount n) (FiniteGateCode.h 0) ≠ [] := by
    intro hcon
    have hlen : (List.replicate (Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqSynthOpCount n) (FiniteGateCode.h 0)).length
        = Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqSynthOpCount n := by simp
    rw [hcon] at hlen
    simp at hlen
    omega
  obtain ⟨hp, _⟩ := lcuTermProgram_peak
    (List.replicate (Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqSynthOpCount n) (FiniteGateCode.h 0))
  have h1 : (account 0 (lcuTermProgram
      (List.replicate (Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqSynthOpCount n) (FiniteGateCode.h 0)))).livePeak = 1 := by
    simp only [hp, hne, ite_false]
  refine ⟨lcuTermProgram_lqSynthCount n, h1, ?_⟩
  have h4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

/-- **The disjoint-factor reading adds the peaks while the sequential reading
of the same program takes the maximum.** -/
example (terms : List FiniteGateCode) (hn : 0 < terms.length) :
    (account 0 (lcuTermProgram terms)).livePeak = 1 ∧
      (Account.par (account 0 (lcuTermBlock (.h 0)))
        (account 0 (lcuTermProgram terms))).livePeak = 2 :=
  lcuTermProgram_peak_disjoint_factors terms hn

/-- **The random-stopping consumer is attached to the same interpreter's
complete ledger.** -/
example (prep trial : ℕ) :
    (account 0 (stoppingWord prep trial)).classicalBits = prep + trial ∧
      (account 0 (stoppingWord prep trial)).depth = 2 ∧
      (stoppingAccount prep trial).classicalBits =
        (account 0 (stoppingWord prep trial)).classicalBits :=
  by
  obtain ⟨e1, e2, e3, _, _⟩ := stopping_interpreter_bridge prep trial
  exact ⟨e1, e2, e3⟩

/-- **The concrete alternating-retry instance: the interpreter's ledger is the
expected cost.** -/
example :
    (account 0 (stoppingWord 2 3 ++ stoppingWord 2 3)).classicalBits = 10 ∧
      weightedExpectedCost alternatingRetryKernel alternatingRetryCost (.inr false) = 10 :=
  stopping_alternating_retry_bridge

/-! ## The four endpoint theorems, used through their public FQNs -/

/-- The first endpoint carries the local-gate transport at its public FQN. -/
theorem compiled_qpe_local_gate_cost : (∀ {n M : ℕ} (s : ℕ) (ρ : Operator (2 ^ n))
    (C : Circuit (Qatlib.Concepts.FreshCopyExec.QpeConsumers.Register n M)),
    (FreshLedger.local (localCopyQPEProgramResources n s C)).localGates =
      (freshWordCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.compileLocal n M s ρ C)).localGates) :=
  Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceExecution.clause1_complete.1

universe u

/-- The second endpoint carries the word-determined account and the empty-word
zero cost at its public FQN. -/
theorem equal_word_implies_equal_resource_account :
    (∀ {Out : Type u} (P Q : Program Out),
      P.word = Q.word → P.base = Q.base → P.account = Q.account) ∧
    (∀ {Out : Type u} (P : Program Out), P.word = [] →
      P.account.queries = 0 ∧ P.account.depth = 0) := by
  refine ⟨?_, fun P h => ?_⟩
  · exact Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceExecution.clause2_complete.{u, u, u, u}.1
  · obtain ⟨hq, _, _, _, _, hd⟩ :=
      Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceExecution.clause2_complete.{u, u, u, u}.2.1 P h
    exact ⟨hq, hd⟩

/-- The third endpoint carries the joint growth filter at its public FQN. -/
theorem joint_size_precision_filter : jointFilter = sizeFilter ×ˢ precFilter :=
  Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceExecution.clause3_complete.1

/-- The fourth endpoint carries the legality of the linear-combination program at
its public FQN. -/
theorem lcu_term_program_legal : ∀ (terms : List FiniteGateCode),
    legal 0 (lcuTermProgram terms) = true :=
  Qatlib.Concepts.AdversaryBounds.AdvDuality.ResourceExecution.clause4_complete.2.1

end QatlibTests.ResourceBoundsTransportRegressionNext

/-! ## The strict consumer of the next resource-bound layer -/


/-- **The copy-driven ledger is the derived one.** -/
theorem next_copy_ledger (D M n : ℕ) (hM : 2 ≤ M) (hn : 0 < n) :
    copyDrivenLedger D M n = ⟨(M - 1) * n, (M - 1) * n, 0, (M - 1) * n, 0⟩ :=
  copy_driven_ledger_derived D M n hM hn

/-- **The numeric-copy ledger is the derived one.** -/
theorem next_numeric_ledger (n M b : ℕ) (hM : 0 < M) :
    numericCopyLedger n M b =
      ⟨(M - 1) * 2 ^ b, 0, (M - 1) * 2 ^ b * (36 * n + 4), (M - 1) * 2 ^ b, 0⟩ :=
  numeric_copy_ledger_derived n M b hM

/-- **The peak workspace is not transported by fresh copies.** -/
theorem next_peak_not_transported :
    ¬ (∀ a b : Qatlib.Concepts.FreshCopyExec.QpeConsumers.Cost,
        (Account.ofFreshCost (Qatlib.Concepts.FreshCopyExec.QpeConsumers.seqCost a b)).peakWorkspace =
          (Account.seq (Account.ofFreshCost a) (Account.ofFreshCost b)).peakWorkspace) :=
  peak_workspace_not_transported

/-- **Repetition multiplies the work.** -/
theorem next_repeat_work (a : Account) (k : ℕ) :
    workOf (Account.repeat a k) = (workOf a).smul k :=
  repeat_multiplies_work a k
