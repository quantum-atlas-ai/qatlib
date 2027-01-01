/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A common speed limit across both parts of the schedule

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- The same strict descent and speed bound hold for any two instants,
including those on opposite sides of the join. -/
theorem program_drop (n d : ℕ) [NeZero n] {B Y q a σ s t : ℝ}
    (hb : 0 < B) (ha : 0 < a) (hq : 0 < q)
    (h1 : B/a ≤ σ) (h2 : 2*Y/q ≤ σ) (hst : s < t) (ht : t ≤ a+q*Y) :
    0 < program n d B Y q a s - program n d B Y q a t ∧
    program n d B Y q a s - program n d B Y q a t ≤ σ*(t-s) := by
  have hp := div_pos hb ha
  rcases le_or_gt t a with hl|hl
  · rw [ramp_drop _ _ _ _ _ (hst.le.trans hl) hl]
    exact ⟨mul_pos hp (sub_pos.mpr hst),mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hst.le)⟩
  rcases le_or_gt a s with hr|hr
  · obtain ⟨hx,hy⟩ := sweep_drop n d B hq hr hst ht
    exact ⟨hx,hy.trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hst.le))⟩
  obtain ⟨hx,hy⟩ := sweep_drop n d B hq (le_refl a) hl ht
  have hz := ramp_drop n d B Y q hr.le (le_refl a)
  have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hr.le)
  have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hl.le)
  constructor
  · linarith [mul_pos hp (sub_pos.mpr hr)]
  · linarith

/-- The schedule is strictly decreasing from its initial value all the
way to the localized endpoint. -/
theorem program_antitone (n d : ℕ) [NeZero n] {B Y q a : ℝ}
    (hb : 0 < B) (ha : 0 < a) (hq : 0 < q) :
    StrictAntiOn (program n d B Y q a) (Set.Icc 0 (a+q*Y)) := by
  intro s _ t ht hst
  exact sub_pos.mp (program_drop n d hb ha hq (le_max_left _ _) (le_max_right _ _)
    hst ht.2).1

/-- The operator stays in the prescribed nonnegative coupling range
for the full search. -/
theorem program_range (n d : ℕ) [NeZero n] {B Y q a t : ℝ}
    (hb : 0 < B) (hy : 0 ≤ Y) (ha : 0 < a) (hq : 0 < q)
    (ht : t ∈ Set.Icc 0 (a+q*Y)) :
    program n d B Y q a t ∈ Set.Icc 0 (coupling n d Y + B) := by
  have hm := (program_antitone n d (Y:=Y) hb ha hq).antitoneOn
  have hl := hm ht (Set.right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  have hu := hm (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  rw [program_end n d B a hy hq] at hl
  rw [program_start n d B Y q ha] at hu
  exact ⟨hl,hu⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
