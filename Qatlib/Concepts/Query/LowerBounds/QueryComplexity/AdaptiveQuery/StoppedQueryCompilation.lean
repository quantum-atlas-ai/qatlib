/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.ExactMacroCompilation
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.AdaptiveClassicalSimulationBeal
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.AdaptiveQueryConsumers

/-!
# From finite stopping to fixed query budgets

When a finite observed circuit would exceed a query cutoff, replace that continuation by
rejection. The discarded accepting weight is bounded by the original expected query count
divided by one more than the cutoff. This yields a single coherent word for an arbitrary promise,
and a deterministic simulation bound for total Boolean functions. The results concern finite
trees with a common initial state and a worst-input bound on the expected query count.
-/

@[expose] public section

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.QueryComplexity.DegreeMethod (blockSensitivity BoolQueryTree)
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Concepts.QueryComplexity.AdaptiveQuery

variable {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- One oracle-independent unitary word simulates the query-truncated tree. On every input in
the promise, its acceptance falls below the original by at most the uniform tail bound. -/
theorem observed_expected_budget_compilation
    (P : ObservedCircuit ((Fin n × Bool) × W)) (hP : observedWellFormed P)
    (ψ : QState ((Fin n × Bool) × W)) (promise : (Fin n → Bool) → Prop) (B : ℝ) (K : ℕ)
    (hB : ∀ x, promise x → expectedObservedQueries (workspaceBitOracle x) P ψ ≤ B) :
    let T := truncateObservedQueries P K
    ∃ C : Circuit ((Fin n × Bool) × (W × Fin (observedTreeNodes T + 1) × Bool)),
      IsUnitaryCircuit C ∧ QueryCount C ≤ K ∧ GateCount C = 1 + 3 * QueryCount C ∧
      ∀ x, promise x →
        let p := MeasureProb (Run (workspaceBitOracle x) C (deferredObservedInput ψ))
          (adaptiveObservedHistoryEvent T (observedTreeNodes T))
        let a := observedAcceptance (workspaceBitOracle x) P ψ
        a - B / (K + 1 : ℕ) ≤ p ∧ p ≤ a := by
  dsimp only
  let T := truncateObservedQueries P K
  obtain ⟨C, hc, hq, hg, ha⟩ := observed_acceptance_exact_macro_cost T
    (observedWellFormed_truncate P hP K)
  have hdepth : observedQueryDepth T ≤ K := by
    rw [observedQueryDepth_eq_budget]
    exact observedQueryBudget_truncate_le P K
  refine ⟨C, hc, by simpa only [hq] using hdepth, hg, ?_⟩
  intro x hx
  rw [ha x ψ]
  refine ⟨?_, observedAcceptance_truncate_le (workspaceBitOracle x) P ψ K⟩
  apply le_trans _ (observedAcceptance_sub_expected_le_truncate (workspaceBitOracle x) P ψ K)
  exact sub_le_sub_left (div_le_div_of_nonneg_right (hB x hx) (by positivity)) _

/-- Rejecting when the budget is exhausted increases the Boolean decision error from at most
one sixth to at most one third under the given expected-query bound. -/
private theorem truncate_error
    (P : ObservedCircuit ((Fin n × Bool) × W)) (ψ : QState ((Fin n × Bool) × W))
    (f : (Fin n → Bool) → Bool) (K : ℕ)
    (herr : ∀ x, |observedAcceptance (workspaceBitOracle x) P ψ -
      (if f x then (1 : ℝ) else 0)| ≤ 1 / 6)
    (hB : ∀ x, expectedObservedQueries (workspaceBitOracle x) P ψ ≤ ((K : ℝ) + 1) / 6) :
    ∀ x, |observedAcceptance (workspaceBitOracle x) (truncateObservedQueries P K) ψ -
      (if f x then (1 : ℝ) else 0)| ≤ 1 / 3 := by
  intro x
  have hlo := observedAcceptance_sub_expected_le_truncate (workspaceBitOracle x) P ψ K
  have hhi := observedAcceptance_truncate_le (workspaceBitOracle x) P ψ K
  have htail : expectedObservedQueries (workspaceBitOracle x) P ψ / (K + 1 : ℕ) ≤ 1 / 6 := by
    rw [Nat.cast_add, Nat.cast_one]
    apply (div_le_iff₀ (by positivity)).2
    linarith [hB x]
  obtain ⟨hl, hh⟩ := abs_le.mp (herr x)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For a total Boolean function, a normalized finite observed algorithm with error at most
one sixth and expected query count at most `(K+1)/6` on every input yields a block-sensitivity
bound and an exact deterministic decision tree, with constants uniform in the input size. -/
theorem observed_expected_budget_classical [Nonempty W]
    (P : ObservedCircuit ((Fin n × Bool) × W)) (hP : observedWellFormed P)
    (ψ : QState ((Fin n × Bool) × W)) (hψ : Normalized ψ)
    (f : (Fin n → Bool) → Bool) (K : ℕ)
    (herr : ∀ x, |observedAcceptance (workspaceBitOracle x) P ψ -
      (if f x then (1 : ℝ) else 0)| ≤ 1 / 6)
    (hB : ∀ x, expectedObservedQueries (workspaceBitOracle x) P ψ ≤ ((K : ℝ) + 1) / 6) :
    blockSensitivity f ≤ 16 * K ^ 2 ∧
      ∃ t : BoolQueryTree (Fin n) Bool,
        (∀ x, (BoolQueryTree.Run x t).1 = f x) ∧ t.MaxQueries ≤ 4096 * K ^ 6 := by
  let T := truncateObservedQueries P K
  have ht := observedWellFormed_truncate P hP K
  have hk : observedQueryDepth T ≤ K := by
    rw [observedQueryDepth_eq_budget]
    exact observedQueryBudget_truncate_le P K
  have he := truncate_error P ψ f K herr hB
  have hbs := (adaptiveBlockSensitivityQueryBound n W T ψ f ht hψ).1 he
  obtain ⟨t, hrun, hcost⟩ := (adaptiveClassicalSimulation n W T ψ f ht hψ he).1
  exact ⟨hbs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)),
    t, hrun, hcost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))⟩

/-- A finite observed parity algorithm of error at most one sixth and uniform expected cost at
most `(K+1)/6` has input width at most `2K`. -/
theorem observed_expected_budget_parity [Nonempty W] (hn : 0 < n)
    (P : ObservedCircuit ((Fin n × Bool) × W)) (hP : observedWellFormed P)
    (ψ : QState ((Fin n × Bool) × W)) (hψ : Normalized ψ) (K : ℕ)
    (herr : ∀ x, |observedAcceptance (workspaceBitOracle x) P ψ -
      (if (Finset.univ.filter (fun i => x i = true)).card % 2 = 1 then (1 : ℝ) else 0)| ≤ 1 / 6)
    (hB : ∀ x, expectedObservedQueries (workspaceBitOracle x) P ψ ≤ ((K : ℝ) + 1) / 6) :
    n ≤ 2 * K := by
  let T := truncateObservedQueries P K
  let parity (x : Fin n → Bool) := decide ((Finset.univ.filter (fun i => x i = true)).card % 2 = 1)
  have he := truncate_error P ψ parity K (by simpa [parity] using herr) hB
  have hlo := observed_actual_adaptive_parity_query_lower_bound n W T ψ hn
    (observedWellFormed_truncate P hP K) hψ (by simpa [parity] using he)
  rw [observedQueryDepth_eq_budget] at hlo
  exact hlo.trans (Nat.mul_le_mul_left _ (observedQueryBudget_truncate_le P K))

end Qatlib.Concepts.QueryComplexity.AdaptiveQuery
