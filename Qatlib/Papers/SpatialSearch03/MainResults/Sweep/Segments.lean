/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Drops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Descent estimates on linear and affine-coordinate intervals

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

/-- The linear entrance has speed B/a. -/
theorem drops_linear {γ : ℝ → ℝ} {B a r σ : ℝ} (hb : 0 < B) (ha : 0 < a)
    (hs : B/a ≤ σ) (he : ∀ u ∈ Set.Icc 0 a, γ u = r + B/a*(a-u)) :
    DropsOn γ 0 a σ := by
  intro s t hx hst ht
  rw [he s ⟨hx,hst.le.trans ht⟩,he t ⟨hx.trans hst.le,ht⟩,
    show r+B/a*(a-s)-(r+B/a*(a-t)) = B/a*(t-s) by ring]
  exact ⟨mul_pos (div_pos hb ha) (sub_pos.mpr hst),
    mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hst.le)⟩

/-- A coordinate interval can use the rate bound to obtain a speed
ceiling even when its starting parameter is large. -/
theorem drops_capped (n d : ℕ) [NeZero n] {γ : ℝ → ℝ} {Y q a b M σ : ℝ}
    (hq : 0 < q) (hb : b ≤ a+q*Y) (hm : 1 ≤ M) (hu : coupling n d Y ≤ M)
    (hs : 2*M/q ≤ σ)
    (he : ∀ u ∈ Set.Icc a b, γ u = coupling n d (coordinate Y q a u)) :
    DropsOn γ a b σ := by
  intro s t hx hst ht
  have h1 := coordinate_range hq (show s ∈ Set.Icc a (a+q*Y) from
    ⟨hx,hst.le.trans (ht.trans hb)⟩)
  have h2 := coordinate_range hq (show t ∈ Set.Icc a (a+q*Y) from
    ⟨hx.trans hst.le,ht.trans hb⟩)
  have hlt : coordinate Y q a t < coordinate Y q a s :=
    sub_lt_sub_left (div_lt_div_of_pos_right (sub_lt_sub_right hst a) hq) _
  have hh := (coupling_strict n d).monotoneOn h1.1 (h1.1.trans h1.2) h1.2
  rw [he s ⟨hx,hst.le.trans ht⟩,he t ⟨hx.trans hst.le,ht⟩]
  refine ⟨sub_pos.mpr (coupling_strict n d h2.1 h1.1 hlt),
    (coupling_move_cap n d h2.1 hlt.le hm (hh.trans hu)).trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hst.le))
  unfold coordinate
  exact le_of_eq (by ring)

/-- The final coordinate interval can always use its own initial
coordinate to control the speed. -/
theorem drops_last (n d : ℕ) [NeZero n] {γ : ℝ → ℝ} {Z Q b σ : ℝ}
    (hq : 0 < Q) (hs : 2*Z/Q ≤ σ)
    (he : ∀ u ∈ Set.Icc b (b+Q*Z), γ u = coupling n d (coordinate Z Q b u)) :
    DropsOn γ b (b+Q*Z) σ := by
  intro s t hx hst ht
  obtain ⟨hp,hu⟩ := sweep_drop n d 0 hq hx hst ht
  rw [program_last _ _ _ _ _ hx,program_last _ _ _ _ _ (hx.trans hst.le)] at hp hu
  rw [he s ⟨hx,hst.le.trans ht⟩,he t ⟨hx.trans hst.le,ht⟩]
  exact ⟨hp,hu.trans (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hst.le))⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
