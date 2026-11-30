/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SpanProgReich09.MainResults.FreeInputQuotient
import Mathlib.Tactic.NormNum

/-! Check quotienting a free column and preserving a nonzero labeled cost. -/

set_option warningAsError true

open Qatlib.Papers.SpanProgReich09.MainResults

namespace QatlibTests.SpanProgReich09FreeInputQuotient

private noncomputable def freeColumn : ℂ →ₗ[ℂ] ℂ × ℂ := LinearMap.inl ℂ ℂ ℂ

example : (3 : ℝ) ∈ positiveCosts
      (0 : ℂ →ₗ[ℂ] (ℂ × ℂ) ⧸ freeColumn.range) (freeColumn.range.mkQ (2, 1))
      (fun _ : Unit => freeColumn.range.mkQ (0, 1)) {()} (fun _ => 3) := by
  rw [quotient_positive_costs]
  refine ⟨fun _ => 1, 2, ?_, ?_⟩
  · simp [freeColumn, labeledCombination]
  · norm_num

example : (3 : ℝ) ∈ negativeCosts
      (0 : ℂ →ₗ[ℂ] (ℂ × ℂ) ⧸ freeColumn.range) (freeColumn.range.mkQ (2, 1))
      (fun _ : Unit => freeColumn.range.mkQ (0, 1)) ∅ (fun _ => 3) := by
  rw [quotient_negative_costs]
  refine ⟨LinearMap.snd ℂ ℂ ℂ, rfl, ?_, ?_, ?_⟩
  · intro u
    simp [freeColumn]
  · simp
  · norm_num

end QatlibTests.SpanProgReich09FreeInputQuotient
