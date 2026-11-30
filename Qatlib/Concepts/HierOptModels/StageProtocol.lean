/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Set.Image
public import Mathlib.Logic.Function.Basic

/-!
# Frozen inputs and active parameter domains in staged optimization

Each stage has its own parameter type. Replaying the chosen parameters before
the active stage determines the input state used by all trials of that stage.
This control layer can run the learned-projector stage words of
[Zhou, An and Liu, §II](https://arxiv.org/abs/2609.28888v1) or another ordered dynamics.
The optimization domain restricts the active trial parameters. Optimizer
convergence and stability of the stage dynamics are separate properties.
-/

@[expose] public section

namespace Qatlib.Concepts.HierOptModels

universe u v

variable {State : Type u} {Angle : ℕ → Type v}

/-- Apply the selected stage dynamics chronologically from the initial state. -/
def frozenState (step : (k : ℕ) → State → Angle k → State)
    (chosen : (k : ℕ) → Angle k) (initial : State) : ℕ → State
  | 0 => initial
  | k + 1 => step k (frozenState step chosen initial k) (chosen k)

/-- The replay state before a stage depends only on the parameters at earlier stages. -/
theorem frozen_state_congr (step : (k : ℕ) → State → Angle k → State)
    (left right : (k : ℕ) → Angle k) (initial : State) (depth : ℕ)
    (h : ∀ k, k < depth → left k = right k) :
    frozenState step left initial depth = frozenState step right initial depth := by
  induction depth with
  | zero => rfl
  | succ d ih =>
    rw [frozenState, frozenState, ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self d))),
      h d (Nat.lt_succ_self d)]

/-- Replacing the active parameter preserves the exact frozen input, even if the
stage dynamics read that input to construct a mixer. -/
theorem frozen_state_before_update (step : (k : ℕ) → State → Angle k → State)
    (chosen : (k : ℕ) → Angle k) (initial : State) (stage : ℕ) (candidate : Angle stage) :
    frozenState step (Function.update chosen stage candidate) initial stage =
      frozenState step chosen initial stage := by
  apply frozen_state_congr
  intro k hk
  exact Function.update_of_ne (Nat.ne_of_lt hk) _ _

/-- Replaying a changed active parameter through that stage agrees with a single
trial on the original frozen input. -/
theorem frozen_state_after_update (step : (k : ℕ) → State → Angle k → State)
    (chosen : (k : ℕ) → Angle k) (initial : State) (stage : ℕ) (candidate : Angle stage) :
    frozenState step (Function.update chosen stage candidate) initial (stage + 1) =
      step stage (frozenState step chosen initial stage) candidate := by
  rw [frozenState, frozen_state_before_update, Function.update_self]

/-- The outputs accessible to the active optimization domain while the prefix is frozen. -/
def activeStageOutputs (step : (k : ℕ) → State → Angle k → State)
    (chosen : (k : ℕ) → Angle k) (initial : State) (stage : ℕ)
    (allowed : Set (Angle stage)) : Set State :=
  (step stage (frozenState step chosen initial stage)) '' allowed

/-- The attainable output set is exactly what one obtains by replaying each allowed
single-stage replacement through the active stage. -/
theorem active_stage_outputs_eq (step : (k : ℕ) → State → Angle k → State)
    (chosen : (k : ℕ) → Angle k) (initial : State) (stage : ℕ)
    (allowed : Set (Angle stage)) :
    activeStageOutputs step chosen initial stage allowed =
      (fun candidate => frozenState step (Function.update chosen stage candidate) initial
        (stage + 1)) '' allowed := by
  unfold activeStageOutputs
  simp only [frozen_state_after_update]

end Qatlib.Concepts.HierOptModels
