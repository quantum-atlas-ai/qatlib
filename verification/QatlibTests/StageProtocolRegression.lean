/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.HierOptModels.StageProtocol
import Qatlib.Papers.ProjectorQAOA26.StageStability.ActualStages

set_option warningAsError true

open Qatlib.Concepts.HierOptModels
open Qatlib.Papers.ProjectorQAOA26.StageStability
open Matrix

example {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (setup : ℕ → Bool → StageData I) (chosen : ℕ → Bool) (initial : I → ℂ) (k : ℕ) :
    frozenState (Angle := fun _ => Bool)
      (fun j before angle => stageWord (setup j angle) before *ᵥ before) chosen initial k =
    actualStates (fun j => setup j (chosen j)) initial k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [frozenState, actualStates, ih]
