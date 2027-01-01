/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.AdaptiveQuery.RawProcess.ObservedCircuitLaws

@[expose] public section

/-!
# Classical readout of a recorded measurement history preserves every query count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Threshold

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveQuery.RawProcess
open Qatlib.Foundations.PureStateMath

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A classical postprocessor sees the list of measurement outcomes and the terminal bit. -/
abbrev Readout (α : Type) := List (ℕ × ℕ) → Bool → α

/-- Amend only the halt bits. Every observed outcome is available to later continuations. -/
def postprocess (P : ObservedCircuit I) (f : Readout Bool) : ObservedCircuit I :=
  match P with
  | .halt b => .halt (f [] b)
  | .step a Q => .step a (postprocess Q f)
  | .measure n l Q =>
    .measure n l (fun i => postprocess (Q i) (fun os => f ((n, i.val) :: os)))
  | .project A Q R =>
    .project A (postprocess Q (fun os => f ((2, 0) :: os)))
      (postprocess R (fun os => f ((2, 1) :: os)))

/-- The same gates, oracles, projectors and measurement labels remain well formed. -/
theorem postprocess_well_formed (P : ObservedCircuit I) (f : Readout Bool)
    (hP : observedWellFormed P) : observedWellFormed (postprocess P f) := by
  induction P generalizing f with
  | halt => trivial
  | step a Q ih =>
    cases a with
    | gate U => exact ⟨hP.1, ih _ hP.2⟩
    | query => exact ih _ hP
  | measure n l Q ih => exact fun i => ih i _ (hP i)
  | project A Q R ihQ ihR => exact ⟨hP.1, ihQ _ hP.2.1, ihR _ hP.2.2⟩

/-- All traces have their original state, history and resource counters. -/
theorem postprocess_traces (O : Matrix I I ℂ) (P : ObservedCircuit I)
    (f : Readout Bool) (ψ : QState I) :
    observedTraces O (postprocess P f) ψ =
      (observedTraces O P ψ).map (fun u => { u with accepted := f u.outcomes u.accepted }) := by
  induction P generalizing f ψ with
  | halt => rfl
  | step a Q ih =>
    cases a <;> simp only [postprocess, observedTraces, ih, List.map_map, Function.comp_def]
  | measure n l Q ih =>
    simp only [postprocess, observedTraces, ih, List.map_flatten, List.map_ofFn, List.map_map,
      Function.comp_def]
  | project A Q R ihQ ihR =>
    simp only [postprocess, observedTraces, ihQ, ihR, List.map_append, List.map_map,
      Function.comp_def]

/-- Postprocessing costs no extra oracle calls, also for histories of unequal duration. -/
theorem postprocess_cost (O : Matrix I I ℂ) (P : ObservedCircuit I)
    (f : Readout Bool) (ψ : QState I) :
    expectedObservedQueries O (postprocess P f) ψ = expectedObservedQueries O P ψ := by
  simp only [expectedObservedQueries_eq_sum, postprocess_traces, List.map_map, Function.comp_def]

/-- Born mass of the terminal histories with a specified classical property. -/
def eventMass (O : Matrix I I ℂ) (P : ObservedCircuit I) (ψ : QState I)
    (f : Readout Bool) : ℝ :=
  (((observedTraces O P ψ).filter (fun u => f u.outcomes u.accepted)).map
    (fun u => branchMass u.state)).sum

/-- The observed circuit realizes the desired postprocessed event with its exact Born mass. -/
theorem postprocess_event (O : Matrix I I ℂ) (P : ObservedCircuit I)
    (f : Readout Bool) (ψ : QState I) :
    observedAcceptance O (postprocess P f) ψ = eventMass O P ψ f := by
  simp only [observedAcceptance_eq_sum, postprocess_traces, List.filter_map, List.map_map,
    Function.comp_def, eventMass]

end Qatlib.Papers.QCounting98.MainResults.Threshold
