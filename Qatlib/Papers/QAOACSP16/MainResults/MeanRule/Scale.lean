/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Pairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit smoothing and gain scales

All large-degree cutoffs here are polynomial in the reciprocal of
the given moment floor. This keeps the resulting high-degree gain
single exponential in the arity.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Smooth

/-- Margin in natural fluctuation units. -/
def margin (δ : ℝ) := δ^3/64

/-- Half-width multiplier for the central band. -/
def width (δ : ℝ) := margin δ ^ 2 * δ / 4

/-- Sufficient scale for the discrete smoothing comparison. -/
def cutoff (δ : ℝ) := 16/(width δ ^ 2 * margin δ)

variable {δ H : ℝ}

/-- Strict positivity of the retained coefficient. -/
theorem margin_pos (hp : 0 < δ) : 0 < margin δ := by unfold margin;positivity

/-- Strict positivity of the smoothing interval multiplier. -/
theorem width_pos (hp : 0 < δ) : 0 < width δ := by unfold width margin;positivity

/-- Strict positivity of the threshold. -/
theorem cutoff_pos (hp : 0 < δ) : 0 < cutoff δ := by unfold cutoff width margin;positivity

/-- The widths are bounded by one in the admissible range. -/
theorem scale_order (hp : 0 < δ) (hu : δ ≤ 1) :
    width δ ≤ margin δ ∧ margin δ ≤ 1 := by
  have hm : margin δ ≤ 1 := by
    unfold margin
    linarith only [pow_le_one₀ hp.le hu (n := 3)]
  refine ⟨?_,hm⟩
  have he := margin_pos hp
  have h₁ : margin δ ^ 2 ≤ margin δ := by rw [sq]; exact mul_le_of_le_one_right he.le hm
  unfold width
  linarith only [h₁,he,mul_le_mul_of_nonneg_left hu (sq_nonneg (margin δ))]

/-- The linear test has room to add the two units needed by a deletion.
At this scale, the two smoothing errors also fit the allocated budget. -/
theorem ready (hp : 0 < δ) (hu : δ ≤ 1) (h : cutoff δ ≤ H) :
    2 ≤ width δ * H ∧ 8*H^2 ≤ (width δ * H)^2 * (margin δ * H) := by
  have he := margin_pos hp
  have ht := width_pos hp
  have hH := (cutoff_pos hp).trans_le h
  have hs := (div_le_iff₀ (by positivity : 0 < width δ^2 * margin δ)).mp h
  obtain ⟨h₁,h₂⟩ := scale_order hp hu
  have hl : width δ^2 * margin δ ≤ width δ :=
    (mul_le_of_le_one_right (sq_nonneg _) h₂).trans (by
      rw [sq]
      exact mul_le_of_le_one_right ht.le (h₁.trans h₂))
  constructor
  · linarith only [hs,mul_le_mul_of_nonneg_left hl hH.le]
  · linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg H),sq_nonneg H]

/-- The amount charged for truncation leaves a strictly positive margin. -/
theorem budget (hp : 0 < δ) (hu : δ ≤ 1) (hH : 0 < H) :
    3*(margin δ*H) ≤ δ*(δ^2/4*H - width δ*H) := by
  have he := margin_pos hp
  have hs := (scale_order hp hu).1
  have ht : δ*width δ ≤ margin δ :=
    (mul_le_of_le_one_left (width_pos hp).le hu).trans hs
  unfold margin at ht ⊢
  linarith only [mul_le_mul_of_nonneg_right ht hH.le,show 0 ≤ δ^3*H by positivity]

end Qatlib.Papers.QAOACSP16.MainResults.Smooth
