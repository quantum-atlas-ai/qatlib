/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Execution.Cost.ResourceBounds.CostLedger.MacroExpansion
public import Qatlib.Foundations.Execution.Cost.ResourceBounds.ReplayLedger.RetryBudget
import Mathlib.Tactic.Ring

/-!
# Costs of frozen forward and inverse replay

A reversible source word provides its inverse as executable commands. A replay stage runs the
word, a connector, the inverse, a second connector, and the word again. Its inverse executes
the corresponding inverse words in reverse order. Both directions are priced from actual
source observations. The sum of their charges follows a recurrence with multiplier three
when the two connectors are fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.ResourceBounds.ReplayLedger

open CostLedger
open Qatlib.Foundations.PureStateMath

variable {n : ℕ} {machine : Machine n}

/-- Source observations depend on the executed word independently of the input amplitudes. -/
theorem sourceTrace_independent (word : List (Command machine)) (ψ φ : QState (Basis n)) :
    (executeSource word ψ).trace = (executeSource word φ).trace := by
  induction word generalizing ψ φ with
  | nil => rfl
  | cons cmd rest ih =>
    cases cmd with
    | primitive op =>
      simp [executeSource, ih (op.advance ψ) (op.advance φ)]
    | invoke m =>
      simp [executeSource, execute_trace, ih (ApplyGate m.gate.val ψ) (ApplyGate m.gate.val φ)]

/-- The accumulated charge from the given source execution. -/
noncomputable def sourceCharge (price : CostLedger.Event → ℝ) (word : List (Command machine))
    (ψ : QState (Basis n)) : ℝ := eventCost price (executeSource word ψ).trace

/-- The source-event charges of sequential words add. -/
theorem sourceCharge_append (price : CostLedger.Event → ℝ) (a b : List (Command machine))
    (ψ : QState (Basis n)) :
    sourceCharge price (a ++ b) ψ = sourceCharge price a ψ + sourceCharge price b ψ := by
  simp only [sourceCharge, execute_source_append, eventCost_append]
  rw [sourceTrace_independent b (executeSource a ψ).final ψ]

/-- Two executable source words whose actions are inverse on all input states. -/
structure InverseWords (machine : Machine n) where
  /-- The forward execution word. -/
  forward : List (Command machine)
  /-- The inverse execution word. -/
  backward : List (Command machine)
  /-- Executing forward and then backward restores the input. -/
  forward_backward : ∀ ψ, (executeSource backward (executeSource forward ψ).final).final = ψ
  /-- Executing backward and then forward restores the input. -/
  backward_forward : ∀ ψ, (executeSource forward (executeSource backward ψ).final).final = ψ

/-- Exchange the forward and inverse directions of a reversible word. -/
def InverseWords.reverse (word : InverseWords machine) : InverseWords machine where
  forward := word.backward
  backward := word.forward
  forward_backward := word.backward_forward
  backward_forward := word.forward_backward

/-- Compose two reversible words, reversing the order in their inverse execution. -/
def InverseWords.append (a b : InverseWords machine) : InverseWords machine where
  forward := a.forward ++ b.forward
  backward := b.backward ++ a.backward
  forward_backward ψ := by
    simp [execute_source_append, a.forward_backward, b.forward_backward]
  backward_forward ψ := by
    simp [execute_source_append, a.backward_forward, b.backward_forward]

/-- A frozen replay stage with two reversible connectors between the three executions. -/
def replayStage (word first second : InverseWords machine) : InverseWords machine :=
  (((word.append first).append word.reverse).append second).append word

/-- The forward stage charges two forward executions, one inverse, and the two forward
connectors. The inverse of a source word can have a different price from its forward word. -/
theorem sourceCharge_replayStage_forward (price : CostLedger.Event → ℝ)
    (word first second : InverseWords machine) (ψ : QState (Basis n)) :
    sourceCharge price (replayStage word first second).forward ψ =
      2 * sourceCharge price word.forward ψ + sourceCharge price word.backward ψ +
        sourceCharge price first.forward ψ + sourceCharge price second.forward ψ := by
  simp only [replayStage, InverseWords.append, InverseWords.reverse, sourceCharge_append]
  ring

/-- The two directions of a reversible word priced using the same source event schedule. -/
noncomputable def inversePairCharge (price : CostLedger.Event → ℝ) (word : InverseWords machine)
    (ψ : QState (Basis n)) : ℝ :=
  sourceCharge price word.forward ψ + sourceCharge price word.backward ψ

/-- The forward and inverse pair charge is unchanged after exchanging its directions. -/
theorem inversePairCharge_reverse (price : CostLedger.Event → ℝ) (word : InverseWords machine)
    (ψ : QState (Basis n)) :
    inversePairCharge price word.reverse ψ = inversePairCharge price word ψ := by
  simp [inversePairCharge, InverseWords.reverse, add_comm]

/-- The pair charge of sequential reversible words is additive. -/
theorem inversePairCharge_append (price : CostLedger.Event → ℝ) (a b : InverseWords machine)
    (ψ : QState (Basis n)) :
    inversePairCharge price (a.append b) ψ =
      inversePairCharge price a ψ + inversePairCharge price b ψ := by
  simp only [inversePairCharge, InverseWords.append, sourceCharge_append]
  ring

/-- Each stage charges three copies of the forward-and-inverse pair and both connectors. -/
theorem inversePairCharge_replayStage (price : CostLedger.Event → ℝ)
    (word first second : InverseWords machine) (ψ : QState (Basis n)) :
    inversePairCharge price (replayStage word first second) ψ =
      3 * inversePairCharge price word ψ +
        inversePairCharge price first ψ + inversePairCharge price second ψ := by
  simp only [replayStage, inversePairCharge_append, inversePairCharge_reverse]
  ring

/-- Form a sequence of replay stages, taking the connectors for each stage from fixed schedules. -/
def replayStages (base : InverseWords machine)
    (first second : ℕ → InverseWords machine) : ℕ → InverseWords machine
  | 0 => base
  | k + 1 => replayStage (replayStages base first second k) (first k) (second k)

/-- With identical connector schedules, a change in base cost is multiplied by exactly
`3^k` after `k` stages. -/
theorem inversePairCharge_replayStages_sub (price : CostLedger.Event → ℝ)
    (a b : InverseWords machine) (first second : ℕ → InverseWords machine)
    (ψ : QState (Basis n)) (k : ℕ) :
    inversePairCharge price (replayStages a first second k) ψ -
        inversePairCharge price (replayStages b first second k) ψ =
      3 ^ k * (inversePairCharge price a ψ - inversePairCharge price b ψ) := by
  induction k with
  | zero => simp [replayStages]
  | succ k ih =>
    simp only [replayStages, inversePairCharge_replayStage, pow_succ]
    calc
      _ = 3 * (inversePairCharge price (replayStages a first second k) ψ -
          inversePairCharge price (replayStages b first second k) ψ) := by ring
      _ = _ := by rw [ih]; ring

end Qatlib.Foundations.ResourceBounds.ReplayLedger
