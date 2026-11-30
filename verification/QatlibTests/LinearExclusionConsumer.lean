/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.ValidatedMaps.LinearExclusion
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Foundations.ValidatedMaps

/-- The direction given by subtracting the two residual coordinates cancels their common
linear displacement and certifies exclusion in the unit ball. -/
example (x : ℝ) (hx : ‖x‖ ≤ 1) : (x + 1, x) ≠ (0 : ℝ × ℝ) := by
  let I := ContinuousLinearMap.id ℝ ℝ
  let A : ℝ →L[ℝ] ℝ × ℝ := I.prod I
  let d : (ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
  let F : ℝ → ℝ × ℝ := fun z => A z + (1, 0)
  have hd : d.comp A = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    simp [d, A, I]
  have hcert (z : ℝ) : ‖linearizationRemainder F 0 A z‖ ≤ 0 := by
    simp [linearizationRemainder, F]
  have hbad : ‖d.comp A‖ * 1 + ‖d‖ * 0 < |d (F 0)| := by
    norm_num [hd, F, d]
  have he := excludes_ball_of_bound_violation F 0 A d (fun z _ => hcert z) (.inr hbad) x hx
  simpa [F, A, I] using he

/-- A zero-radius coordinate box excludes the nonzero constant residual by the norm test. -/
example (x : Fin 2 → ℝ) (hx : ∀ i, |x i| ≤ 0) :
    (fun _ : Fin 2 → ℝ => (1 : ℝ)) (0 + x) ≠ 0 := by
  let F : (Fin 2 → ℝ) → ℝ := fun _ => 1
  have hcert (z : Fin 2 → ℝ) : ‖linearizationRemainder F 0 0 z‖ ≤ 0 := by
    simp [linearizationRemainder, F]
  have hbad : boxImageBound (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (fun _ => 0) + 0 < ‖F 0‖ := by
    norm_num [boxImageBound, F]
  exact excludes_box_of_bound_violation F 0 0 0 (fun z _ => hcert z) (.inl hbad) x hx
