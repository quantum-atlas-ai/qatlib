/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QAOAOrig14.MainResults.DepthMonotonicity
import Mathlib.Tactic.NormNum

/-! Check padding after an actual nonidentity cost layer. -/

set_option warningAsError true

open Qatlib.Papers.QAOAOrig14.MainResults

namespace QatlibTests.QAOAOrig14Depth

/-- A scalar phase of minus one is a complex-linear isometry. -/
private noncomputable def negativePhase : ℂ →ₗᵢ[ℂ] ℂ where
  toLinearMap := -LinearMap.id
  norm_map' x := by simp

/-- A test cost family that applies the negative phase at every nonzero angle. -/
private noncomputable def cost (γ : ℝ) : ℂ →ₗᵢ[ℂ] ℂ := by
  classical
  exact if γ = 0 then LinearIsometry.id else negativePhase

example : alternatingState cost (fun _ => LinearIsometry.id) [(1, 0)] (1 : ℂ) = -1 := by
  norm_num [alternatingState, cost, negativePhase]

example : Monotone (optimalValue cost (fun _ => LinearIsometry.id)
    (ContinuousLinearMap.id ℂ ℂ) Set.univ (1 : ℂ)) :=
  optimal_value_monotone cost (fun _ => LinearIsometry.id) _ _ _
    (by simp [cost]) rfl (Set.mem_univ _)

end QatlibTests.QAOAOrig14Depth
