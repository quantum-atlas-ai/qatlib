/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Loose.Trials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A genuinely good row need not have the printed two-shot probability
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Loose

open Physical GridBound

open Filter

/-- All rows in (44) fail the unqualified per-row probability claim when
the degree bound is allowed to be loose, even after rounding up m log m. -/
theorem all_rows : ∀ᶠ D : ℕ in atTop, two.BoundedOccurrence D ∧
    ∀ k i : ℕ, hit D (angle D k i) < 1 - 1/(two.numEquations:ℝ) := by
  filter_upwards [large_degree,small_phase] with D hd h
  refine ⟨bounded hd.1, fun k i => ?_⟩
  have ht := h _ (angle_bound D k i)
  have he := complement hd.1 hd.2 (angle D k i)
  rw [size]
  push_cast
  linarith only [ht,he]

/-- On the same row the expected satisfied count strictly exceeds (45)
but the probability of reaching it in the specified sample is too low.
This concerns one row, not the union of samples from every setting. -/
theorem counterexample : ∀ᶠ D : ℕ in atTop, two.BoundedOccurrence D ∧
    ∃ i ≤ order D, target D two.numEquations <
        (clauses two).mean (p := 1) (fun _ => Real.pi/4)
          (fun _ => angle D (order D) i) ∧
      hit D (angle D (order D) i) < 1 - 1/(two.numEquations:ℝ) := by
  filter_upwards [large_degree,all_rows] with D hd hr
  obtain ⟨i,hi,he⟩ := equation44 hr.1 hd.1 hd.2
  refine ⟨hr.1,i,hi,?_,hr.2 _ _⟩
  have hlog : 0 < Real.log D := by linarith only [hd.2]
  have hp := hd.1
  have hslack : 0 < slack D two.numEquations := by
    rw [size,slack]
    positivity
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hslack) he

end Qatlib.Papers.QAOABddOcc14.MainResults.Loose
