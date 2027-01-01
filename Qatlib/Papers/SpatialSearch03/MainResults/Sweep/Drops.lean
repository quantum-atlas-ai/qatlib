/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Common speed bounds for concatenated pieces of a hopping schedule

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

/-- Strict descent with a global upper speed on an interval. -/
def DropsOn (γ : ℝ → ℝ) (a b σ : ℝ) : Prop :=
  ∀ s t, a ≤ s → s < t → t ≤ b → 0 < γ s - γ t ∧ γ s - γ t ≤ σ*(t-s)

/-- A common bound on the pieces controls the speed across their join. -/
theorem DropsOn.join {γ : ℝ → ℝ} {a b c σ : ℝ}
    (h1 : DropsOn γ a b σ) (h2 : DropsOn γ b c σ) : DropsOn γ a c σ := by
  intro s t hs hst ht
  rcases le_or_gt t b with hl|hl
  · exact h1 s t hs hst hl
  rcases le_or_gt b s with hr|hr
  · exact h2 s t hr hst ht
  obtain ⟨hu,hv⟩ := h1 s b hs hr le_rfl
  obtain ⟨hx,hy⟩ := h2 b t le_rfl hl ht
  constructor <;> linarith

/-- A bound on the descent also controls the range from the endpoint
values alone. -/
theorem DropsOn.range {γ : ℝ → ℝ} {a b σ M : ℝ}
    (h : DropsOn γ a b σ) (ha : γ a ≤ M) (hb : γ b = 0)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : γ t ∈ Set.Icc 0 M := by
  constructor
  · rcases ht.2.eq_or_lt with he|he
    · rw [he,hb]
    · linarith [(h t b ht.1 he le_rfl).1]
  · rcases ht.1.eq_or_lt with he|he
    · rwa [← he]
    · linarith [(h a t le_rfl he ht.2).1]

/-- The derivative bound can also be expressed directly through the
coupling without using the largest coordinate. -/
theorem coupling_slope_rate (n d : ℕ) [NeZero n] (y : ℝ) :
    y*(2*y*(lengthScale n d y)^2/(n:ℝ)^d) ≤ 2*coupling n d y := by
  have hx : lengthScale n d y ^ 2 ≤ ∑ m : V n d, kernel m y := by
    rw [lengthScale_sq]
    exact sum_le_sum fun m _ => by
      rw [sq]
      exact mul_le_of_le_one_right (kernel_range m y).1.le (kernel_range m y).2
  rw [coupling,depth,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (volume_pos n d).le
  linarith [mul_le_mul_of_nonneg_left hx (sq_nonneg y)]

/-- A rate bound M ≥ 1 gives a Lipschitz bound 2M throughout a
nonnegative coordinate interval. -/
theorem coupling_move_cap (n d : ℕ) [NeZero n] {x y M : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hm : 1 ≤ M) (hu : coupling n d y ≤ M) :
    coupling n d y - coupling n d x ≤ 2*M*(y-x) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=coupling n d) (f':=fun u => 2*u*(lengthScale n d u)^2/(n:ℝ)^d)
    (C:=2*M) (fun u _ => (coupling_deriv n d u).hasDerivWithinAt)
    (fun u hu' => by
      have hp := hx.trans hu'.1
      have ht : 0 ≤ 2*u*(lengthScale n d u)^2/(n:ℝ)^d := by positivity
      rw [Real.norm_eq_abs,abs_of_nonneg ht]
      rcases le_total u 1 with h1|h1
      · exact (coupling_slope_le n d hp).trans (by linarith)
      · have hh := (coupling_strict n d).monotoneOn
          (show u ∈ Set.Ici 0 from hp) (show y ∈ Set.Ici 0 from hp.trans hu'.2) hu'.2
        exact (le_mul_of_one_le_left ht h1).trans
          ((coupling_slope_rate n d u).trans (by linarith)))
    (convex_Icc x y) (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  exact (le_abs_self _).trans h

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
