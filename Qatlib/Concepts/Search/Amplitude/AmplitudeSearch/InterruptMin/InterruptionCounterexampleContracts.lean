/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.InterruptedCall
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.ObservedQueryBudget

@[expose] public section

/-!
# Legacy interruption contracts for counterexamples

This module records `InterruptedCallLawsLegacy` and `InterruptedSearchAttemptLegacy` as
propositions for testing earlier interruption semantics. They use query truncation in the
circuit and search-observation identities that later modules examine by counterexample.

The contracts concern the interrupted search calls used in minimum finding [DurrHoyer1996].

## Main statements

* `InterruptedCallLawsLegacy`: The legacy circuit-interruption contract, including an identity
  identifying query truncation with an always-accepting query prefix.
* `InterruptedSearchAttemptLegacy`: The legacy search-attempt contract expressing observation,
  query-count, normalization, success, and reconstruction claims through
  `truncateObservedQueries`.

## References

* [Dürr and Høyer, 1996][DurrHoyer1996]
-/

open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryWordCore.QueryMachinery

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false

namespace Qatlib.Concepts.AmplitudeSearch.InterruptMin

open Qatlib

/-- The legacy circuit-interruption contract, including an identity identifying query truncation
with an always-accepting query prefix. -/
def InterruptedCallLawsLegacy : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (O : Matrix I I ℂ) (C : Circuit I)
    (ψ : QState I) (r : ℕ),
    observedTraces O (observedOfCircuit C (ObservedCircuit.halt true)) ψ
      = [{ state := Run O C ψ, accepted := true, queries := QueryCount C, gates := GateCount C, measurements := 0, outcomes := [] }] ∧
    truncateObservedQueries (observedOfCircuit C (ObservedCircuit.halt true)) r
      = observedOfCircuit (queryPrefix C r) (ObservedCircuit.halt true) ∧
    observedTraces O (observedOfCircuit (queryPrefix C r) (ObservedCircuit.halt true)) ψ
      = [{ state := Run O (queryPrefix C r) ψ, accepted := true, queries := min (QueryCount C) r, gates := GateCount (queryPrefix C r), measurements := 0, outcomes := [] }] ∧
    queryPrefix C r ++ querySuffix C r = C ∧
    Run O (querySuffix C r) (Run O (queryPrefix C r) ψ) = Run O C ψ

end Qatlib.Concepts.AmplitudeSearch.InterruptMin

set_option autoImplicit false

namespace Qatlib.Concepts.AmplitudeSearch.InterruptMin.AQuantumAlgorithmForFindingTheMinimum1999

open Qatlib.Concepts.SearchStopping.GroverSuccess

/-- The legacy search-attempt contract expressing observation, query-count, normalization,
success, and reconstruction claims through `truncateObservedQueries`. -/
def InterruptedSearchAttemptLegacy : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (_hN : 0 < Fintype.card I) (A : Finset I)
    (j r : ℕ),
    let O := BitOracleOn (fun x => decide (x ∈ A))
    let ψ := (WithMinus (Uniform I) : QState (I × Bool))
    (observedAcceptance O
        (truncateObservedQueries (searchPhaseAttempt A j) r) ψ
      = MeasureProb (Run O
          (queryPrefix (LiftCircuit (SearchCircuit I j)) r) ψ)
        (A ×ˢ Finset.univ)) ∧
    (∀ t ∈ observedTraces O
        (truncateObservedQueries (searchPhaseAttempt A j) r) ψ,
      t.queries = min j r) ∧
    (((observedTraces O
        (truncateObservedQueries (searchPhaseAttempt A j) r) ψ).map
        (fun t => branchMass t.state)).sum = 1) ∧
    (MeasureProb (SearchState A j) A - (j : ℝ) / (r + 1)
      ≤ observedAcceptance O
        (truncateObservedQueries (searchPhaseAttempt A j) r) ψ) ∧
    (j ≤ r →
      observedAcceptance O
        (truncateObservedQueries (searchPhaseAttempt A j) r) ψ
        = MeasureProb (SearchState A j) A) ∧
    (Run O (querySuffix (LiftCircuit (SearchCircuit I j)) r)
        (Run O (queryPrefix (LiftCircuit (SearchCircuit I j)) r) ψ)
      = Run O (LiftCircuit (SearchCircuit I j)) ψ)

end Qatlib.Concepts.AmplitudeSearch.InterruptMin.AQuantumAlgorithmForFindingTheMinimum1999
