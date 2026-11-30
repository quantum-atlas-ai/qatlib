/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.PureStateMath.BornBridge.BornDistribution
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.ResourceBounds.AsymBounds.ResourceBounds

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QatlibTests.ResourceBoundsCoreRegression
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QspSimulation.Achievability.HasRealParity
open Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Implementation of the same genuine query program, non-constant measurement outputs, budget upper and lower bounds, and a legitimate zero program. -/
namespace Tests.ResourceBoundTransports
open Matrix
open Qatlib.Concepts.ResourceBounds.AsymBounds.ResourceBounds
open scoped Classical BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

/-- All four unknown marks are read by the same fixed search program; no mark is preloaded into the return field. -/
theorem actual_search :
    Implements (Search.searchProgram 2 () (by decide)) (Search.searchAccess (W:=Unit) 2)
      (Search.searchTask 2) (Search.searchNativeBudget 2) :=
  Search.search_implements 2 () (by decide)

/-- Verifies the `actual_search_all_marks` regression under its original hypotheses. -/
theorem actual_search_all_marks (x : Qatlib.Foundations.PureStateMath.Reg 2) :
    3/4≤eventProb (realLaw (runLaw (Search.searchProgram 2 () (by decide))
      (Search.searchAccess (W:=Unit) 2) x)) (fun y => y=x) := by
  have h := Search.search_success 2 () (by decide) x
  norm_num [Qatlib.Foundations.PureStateMath.card_reg] at h
  linarith

/-- Verifies the `actual_search_error` regression under its original hypotheses. -/
theorem actual_search_error (x : Qatlib.Foundations.PureStateMath.Reg 2) :
    outputError (realLaw (runLaw (Search.searchProgram 2 () (by decide))
      (Search.searchAccess (W:=Unit) 2) x)) (pointMass x)≤1/2 := by
  have h := (actual_search.2 x trivial).1
  norm_num [Search.searchTask,Qatlib.Foundations.PureStateMath.card_reg] at h
  exact h

/-- Verifies the `actual_search_charged` regression under its original hypotheses. -/
theorem actual_search_charged : 1≤(ledger (Search.searchProgram 2 () (by decide))).queries :=
  Search.search_nonzero_query 2 () (by decide)

/-- Verifies the `actual_search_counts` regression under its original hypotheses. -/
theorem actual_search_counts :
    (ledger (Search.searchProgram 2 () (by decide))).queries=singletonSearchIterations 2 ∧
    (ledger (Search.searchProgram 2 () (by decide))).macroGates=3*singletonSearchIterations 2+3 ∧
    (ledger (Search.searchProgram 2 () (by decide))).depth=4*singletonSearchIterations 2+3 := by
  simpa only [ledger,derive_queries,derive_macroGates,derive_depth] using
    Search.search_counts 2 () (by decide)

/-- The constant is chosen before the size and before all unknown-mark choices at that size. -/
theorem uniform_search_family :
    ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (hn : 2≤n),
      Implements (Search.searchProgram n () hn) (Search.searchAccess (W:=Unit) n)
        (Search.searchTask n) (Search.searchNativeBudget n) ∧
      ((ledger (Search.searchProgram n () hn)).queries : ℝ)≤c*Real.sqrt (Fintype.card (Qatlib.Foundations.PureStateMath.Reg n) : ℝ) :=
  Search.search_uniform_family ()

/-- Verifies the `actual_parity_output` regression under its original hypotheses. -/
theorem actual_parity_output :
    (realLaw (runLaw Parity.parityTwo (Parity.standardBitAccess (Fin 2) (Qatlib.Foundations.PureStateMath.Reg 2×Bool))
      (fun _ : Fin 2 => false))).prob true=0 ∧
    (realLaw (runLaw Parity.parityTwo (Parity.standardBitAccess (Fin 2) (Qatlib.Foundations.PureStateMath.Reg 2×Bool))
      (fun i : Fin 2 => decide (i=0)))).prob true=1 :=
  Parity.parityTwo_actual_nonconstant

/-- Verifies the `actual_parity_one_query` regression under its original hypotheses. -/
theorem actual_parity_one_query : (ledger Parity.parityTwo).queries=1 :=
  Parity.parityTwo_exact_query

/-- Every genuine measurement output carries the one-query ledger of the same execution; the cost cannot be filled in per outcome afterwards. -/
theorem actual_joint_cost (f : Fin 2→Bool) (z : Bool×ResourceCost)
    (hz : z∈(executionLaw Parity.parityTwo (Parity.standardBitAccess (Fin 2) (Qatlib.Foundations.PureStateMath.Reg 2×Bool)) f).support) :
    z.2.queries=1 := by
  rw [executionLaw_cost _ _ _ z hz,Parity.parityTwo_exact_query]

/-- Verifies the `metered_keeps_actual_matrices` regression under its original hypotheses. -/
theorem metered_keeps_actual_matrices (U V O : Matrix Bool Bool ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState Bool) :
    (meteredRun O [.gate U,.query,.gate V] ψ).1=Qatlib.Foundations.PureStateMath.ApplyGate V (Qatlib.Foundations.PureStateMath.ApplyGate O (Qatlib.Foundations.PureStateMath.ApplyGate U ψ)) ∧
    (meteredRun O [.gate U,.query,.gate V] ψ).2.queries=1 ∧
    (meteredRun O [.gate U,.query,.gate V] ψ).2.macroGates=2 ∧
    (meteredRun O [.gate U,.query,.gate V] ψ).2.depth=3 := by
  simp [meteredRun_projection,Qatlib.Foundations.QueryWordCore.Circuit.Run]

/-- The budget of any legitimate program in the same model is bounded below; the query field cannot be rewritten. -/
theorem impossible_zero_budget (P : MeasuredProgram Parity.TwoSpace Bool) (g d : ℕ) :
    ¬Implements P (Parity.standardBitAccess (Fin 2) (Qatlib.Foundations.PureStateMath.Reg 2×Bool)) (Parity.parityTask (Fin 2))
      ⟨0,g,d⟩ := by
  intro h
  have hh := Parity.parity_budget_lower P ⟨0,g,d⟩ h
  norm_num at hh

/-- Verifies the `actual_parity_macro_depth` regression under its original hypotheses. -/
theorem actual_parity_macro_depth :
    (ledger Parity.parityTwo).macroGates≤36 ∧ (ledger Parity.parityTwo).depth≤37 := by
  have hg := gateCount_countedParityCircuit 2
  have hq := queryCount_countedParityCircuit 2
  constructor
  · simpa only [ledger,derive_macroGates,Parity.parityTwo] using hg
  · simp only [ledger,derive_depth,Parity.parityTwo,size_eq_gateCount_add_queryCount]
    omega

def trivialAccess : OracleAccess Bool Bool where
  oracle _ := 1
  unitary _ := Submonoid.one_mem _

/-- A zero-query implementation of the legitimate identity/constant task, showing that the nontrivial-task premise cannot simply be dropped. -/
theorem legitimate_zero_program :
    Implements (idleProgram (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.normalized_ket false) id) trivialAccess
      (idleTask (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.normalized_ket false) id) ⟨0,0,0⟩ :=
  idle_implements _ _ _ _

/-- Verifies the `idle_actual_output` regression under its original hypotheses. -/
theorem idle_actual_output (x : Bool) :
    runLaw (idleProgram (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.normalized_ket false) id) trivialAccess x =
      PMF.pure false := by
  change (Qatlib.Foundations.PureStateMath.BornBridge.bornDistribution (Qatlib.Foundations.PureStateMath.Ket false) (Qatlib.Foundations.PureStateMath.normalized_ket false)).map id=PMF.pure false
  rw [Qatlib.Foundations.PureStateMath.BornBridge.bornDistribution_ket,PMF.map_id]

/-- Verifies the `zero_query_nontrivial` regression under its original hypotheses. -/
theorem zero_query_nontrivial (P : MeasuredProgram ((Qatlib.Foundations.PureStateMath.Reg 2×Bool)×Unit) (Qatlib.Foundations.PureStateMath.Reg 2))
    (hq : Qatlib.Foundations.QueryWordCore.Circuit.QueryCount P.algorithm.circuit=0) (B : Budget) :
    ¬Implements P (Search.searchAccess (W:=Unit) 2) (Search.searchTask 2) B :=
  zero_query_not_implements P _ _ B hq (Search.search_distinguishing 2 (by decide))

/-- Verifies the `same_distribution_error` regression under its original hypotheses. -/
theorem same_distribution_error (p : FinDist (Fin 2)) (v : Fin 2) :
    outputError p (pointMass v)=2*(1-eventProb p (fun y => y=v)) := by
  rw [eventProb_point,outputError_pointMass]

end
end Tests.ResourceBoundTransports

end QatlibTests.ResourceBoundsCoreRegression
