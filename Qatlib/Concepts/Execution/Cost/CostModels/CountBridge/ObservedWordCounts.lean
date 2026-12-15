/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Cost.CostModels.CountBridge
public import Qatlib.Concepts.Execution.Cost.CostModels.CountBridge.ExecutionAccounting

/-!
# Word counts and observed execution costs

The two count fields of a query word agree with the corresponding fields of its
derived resource ledger, under concatenation and repetition. The types record
different information. At a fixed-register macro invocation, the interpreter
supplies the inner query count and scheduled depth as well as the four fields of
the macro step profile.
-/

@[expose] public section

namespace Qatlib.Concepts.CostModels.CountBridge

open Qatlib.Concepts.CostModels.CountBridge
open Qatlib.Concepts.CostModels.Compose (treeCost treeRepeat)
open Qatlib.Concepts.CostModels.Profile (CostProfile serial opaqueProfile emptyProfile)
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
  (ResourceCost StepProfile derive derive_queries derive_macroGates derive_append derive_repeatCircuit
    repeatCost)
open Qatlib.Foundations.PureStateMath (QState)
open Qatlib.Foundations.QueryWordCore.Circuit (Circuit Step RepeatCircuit)
open Qatlib.Foundations.ResourceBounds.CostLedger

/-- Read the two fields shared by the resource ledger and the word's count profile. -/
def resourceWordProfile (cost : ResourceCost) : CostProfile where
  queries := some cost.queries
  macroGates := some cost.macroGates
  oneQ := none
  twoQ := none
  tCount := none
  depth := none
  width := none

/-- The measured counts agree for every choice of macro step profiles. -/
theorem derived_word_profile {I : Type*} (step : Matrix I I ℂ → StepProfile) (word : Circuit I) :
    resourceWordProfile (derive step word) = wordProfile word := by
  ext <;> simp [resourceWordProfile, wordProfile, derive_queries, derive_macroGates]

/-- Serial addition in the derived ledger projects to serial composition of word profiles. -/
theorem derived_append_profile {I : Type*} (step : Matrix I I ℂ → StepProfile)
    (a b : Circuit I) :
    resourceWordProfile (derive step a + derive step b) = serial (wordProfile a) (wordProfile b) := by
  rw [← derive_append, derived_word_profile, profAppend]

/-- The ledger, the repeated word, and the profile tree agree on the two counted fields. -/
theorem derived_repeat_profile {I : Type*} [Fintype I] [DecidableEq I]
    (step : Matrix I I ℂ → StepProfile) (word : Circuit I) (k : ℕ) :
    let repeated := resourceWordProfile (repeatCost (derive step word) k)
    let tree := treeCost (treeRepeat (wordProfile word) k)
    repeated = wordProfile (RepeatCircuit word k) ∧
      repeated.queries = tree.queries ∧ repeated.macroGates = tree.macroGates := by
  dsimp only
  rw [← derive_repeatCircuit, derived_word_profile]
  exact ⟨rfl, (profRepeatQ word k).trans (repeatBridgeQ word k).symm,
    (profRepeatM word k).trans (repeatBridgeM word k).symm⟩

/-- An opaque left segment and an empty left segment give different query
profiles when followed by a single oracle call. -/
theorem opaque_segment_changes_observed_query_count :
    (serial opaqueProfile (wordProfile ([Step.query] : Circuit Unit))).queries = none ∧
      (serial emptyProfile (wordProfile ([Step.query] : Circuit Unit))).queries = some 1 :=
  ⟨rfl, rfl⟩

/-- The source interpreter counts one invocation and preserves every resource
field measured by running that macro's actual implementation. -/
theorem execute_single_macro_account {n : ℕ} {machine : Machine n} (m : Macro machine)
    (ψ : QState (Basis n)) :
    executionCost (executeSource [.invoke m] ψ) =
      { executionCost (execute m.implementation ψ) with macroGates := 1 } := by
  let trace := (execute m.implementation ψ).trace
  have hnone : (traceCost trace).macroGates = 0 := by
    have h := primitive_trace_cost trace
    rw [show primitiveTrace trace = trace from primitive_trace_execute m.implementation ψ] at h
    exact congrArg ResourceCost.macroGates h
  simp only [executeSource, List.append_nil]
  change { traceCost (.macro :: trace) with peakSpace := n } =
    { { traceCost trace with peakSpace := n } with macroGates := 1 }
  have hcharge : traceCost (.macro :: trace) = eventCharge .macro + traceCost trace := rfl
  rw [hcharge]
  ext <;> simp [eventCharge, hnone]

/-- The seven cost components of a fixed-register source invocation come from
the macro step profile, its actual internal queries, and its primitive schedule length. -/
theorem execute_single_macro_step_profile {n : ℕ} {machine : Machine n} (m : Macro machine)
    (ψ : QState (Basis n)) :
    executionCost (executeSource [.invoke m] ψ) =
      { ResourceCost.ofMacroStep (macroStepProfile m ψ) with
        queries := (executionCost (execute m.implementation ψ)).queries
        depth := m.implementation.length } := by
  rw [execute_single_macro_account]
  ext <;> first
    | rfl
    | exact execute_depth _ _
    | exact trace_cost_classical_bits _

end Qatlib.Concepts.CostModels.CountBridge
