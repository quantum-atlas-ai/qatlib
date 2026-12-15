/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Init.Data.Rat.Lemmas
import Lean.Elab.Tactic.Grind

/-! Strict threshold classification and rational interval error bounds.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.FiniteCertCore.ThresholdBands

@[expose] public section

/-- A closed certified interval is ambiguous for strict thresholding
exactly when it starts at or below the threshold and ends above it. -/
theorem ambiguous_iff (lo hi threshold : Rat) :
    ((∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ y ≤ threshold) ∧
      (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ threshold < y)) ↔
    lo ≤ threshold ∧ threshold < hi := by
  constructor
  · rintro ⟨⟨y, hlo, _, hyt⟩, ⟨z, _, hhi, htz⟩⟩
    grind
  · rintro ⟨hlo, hhi⟩
    have horder : lo ≤ hi := by grind
    exact ⟨⟨lo, Rat.le_refl, horder, hlo⟩, ⟨hi, horder, Rat.le_refl, hhi⟩⟩

/-- The doubled midpoint has no worse than a half-width error; any estimate
accurate at both endpoints needs a doubled tolerance at least the width. -/
theorem midpointMinimax (lo hi : Rat) :
    (∀ p : Rat, lo ≤ p → p ≤ hi →
      -(hi - lo) ≤ lo + hi - 2 * p ∧ lo + hi - 2 * p ≤ hi - lo) ∧
    (∀ q e : Rat, q - lo ≤ e → hi - q ≤ e → hi - lo ≤ 2 * e) := by
  grind

/-- A common cap on two nonnegative gauge peaks bounds their signed
difference in both directions. -/
theorem band_from_caps (coarse fine coarseCap fineCap : Rat)
    (hc : 0 ≤ coarse ∧ coarse ≤ coarseCap) (hf : 0 ≤ fine ∧ fine ≤ fineCap) :
    -(max coarseCap fineCap) ≤ fine - coarse ∧ fine - coarse ≤ max coarseCap fineCap := by
  rw [Rat.max_def]
  split <;> grind

end
end Qatlib.Foundations.FiniteCertCore.ThresholdBands
