/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.Basic

import Mathlib.Tactic.Ring

/-!
# Logical preparation costs for learned-projector QAOA

[ZhouAnLiu2026], Appendix F.2 of the [fixed preprint](https://arxiv.org/pdf/2609.28888v1),
counts the preparation and its inverse once per learned-projector mixer layer.
We use the paper's assigned logical costs for the phase separator, mixer and
selective phase. The terminal evaluation is charged once, after preparation.
-/

@[expose] public section

namespace Qatlib.Papers.ProjectorQAOA26

/-- A fixed mixer has its own assigned cost. A learned mixer uses the selective phase. -/
inductive MixerCharge
  | fixed (cost : ℕ)
  | learned (selectivePhase : ℕ)

/-- The depth and assigned costs of one stage in the logical resource ledger. -/
structure LogicalStage where
  depth : ℕ
  separator : ℕ
  mixer : MixerCharge

/-- Count the replay, its inverse, and the selective phase as in Eq. (F.3). -/
def learnedMixerCost (prefixCost selectivePhase : ℕ) : ℕ :=
  2 * prefixCost + selectivePhase

/-- Count the incoming preparation and then all layers of the stage. -/
def LogicalStage.costAfter (stage : LogicalStage) (prefixCost : ℕ) : ℕ :=
  let mixerCost := match stage.mixer with
    | .fixed cost => cost
    | .learned selectivePhase => learnedMixerCost prefixCost selectivePhase
  prefixCost + stage.depth * (stage.separator + mixerCost)

/-- Each fixed stage carries the incoming preparation cost forward once. -/
theorem LogicalStage.fixed_costAfter (p c m prefixCost : ℕ) :
    costAfter ⟨p, c, .fixed m⟩ prefixCost = prefixCost + p * (c + m) :=
  rfl

/-- A learned stage expands to the affine recurrence of Eq. (F.4). -/
theorem LogicalStage.learned_costAfter (p c s prefixCost : ℕ) :
    costAfter ⟨p, c, .learned s⟩ prefixCost = (1 + 2 * p) * prefixCost + p * (c + s) := by
  simp only [costAfter, learnedMixerCost]
  ring

/-- Count how many times a stage charges the cost of its preceding preparation. -/
def LogicalStage.replayMultiplicity (stage : LogicalStage) : ℕ :=
  match stage.mixer with
  | .fixed _ => 1
  | .learned _ => 1 + 2 * stage.depth

/-- Adding to the incoming preparation cost changes a stage's cost by its replay multiplicity. -/
theorem LogicalStage.costAfter_add (stage : LogicalStage) (a extra : ℕ) :
    stage.costAfter (a + extra) = stage.costAfter a + extra * stage.replayMultiplicity := by
  obtain ⟨p, c, m | s⟩ := stage
  · simp only [fixed_costAfter, replayMultiplicity]
    ring
  · simp only [learned_costAfter, replayMultiplicity]
    ring

/-- Evaluate the logical preparation cost in chronological stage order. -/
def preparationCost (initial : ℕ) (stages : List LogicalStage) : ℕ :=
  stages.foldl (fun cost stage => stage.costAfter cost) initial

/-- Charge the terminal evaluation once after preparing and measuring a state, as in Eq. (F.5). -/
def perShotCost (initial terminal : ℕ) (stages : List LogicalStage) : ℕ :=
  preparationCost initial stages + terminal

/-- An extra incoming cost is repeated once per replay, across every subsequent stage. -/
theorem preparationCost_add (stages : List LogicalStage) (initial extra : ℕ) :
    preparationCost (initial + extra) stages =
      preparationCost initial stages + extra * (stages.map LogicalStage.replayMultiplicity).prod := by
  induction stages generalizing initial extra with
  | nil => simp [preparationCost]
  | cons stage rest ih =>
    change preparationCost (stage.costAfter (initial + extra)) rest =
      preparationCost (stage.costAfter initial) rest +
        extra * (stage.replayMultiplicity * (rest.map LogicalStage.replayMultiplicity).prod)
    rw [stage.costAfter_add, ih, Nat.mul_assoc]

/-- Relative to a free initial preparation, its assigned cost is multiplied by the
replay factors of exactly the learned stages. The shared terminal charge cancels. -/
theorem perShotCost_initial_charge (initial terminal : ℕ) (stages : List LogicalStage) :
    perShotCost initial terminal stages =
      perShotCost 0 terminal stages + initial * (stages.map LogicalStage.replayMultiplicity).prod := by
  have h := preparationCost_add stages 0 initial
  rw [Nat.zero_add] at h
  unfold perShotCost
  rw [h]
  ac_rfl

end Qatlib.Papers.ProjectorQAOA26
