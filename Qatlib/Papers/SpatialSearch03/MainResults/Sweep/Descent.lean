/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Program
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Strict descent and explicit speed of the physical coupling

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

/-- On a finite nonnegative interval the coupling is Lipschitz with
constant twice the upper endpoint. -/
theorem coupling_move (n d : ℕ) [NeZero n] {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    coupling n d y - coupling n d x ≤ 2*y*(y-x) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=coupling n d) (f':=fun u => 2*u*(lengthScale n d u)^2/(n:ℝ)^d)
    (C:=2*y) (fun u _ => (coupling_deriv n d u).hasDerivWithinAt)
    (fun u hu => by
      have hu' := hx.trans hu.1
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact (coupling_slope_le n d hu').trans (by linarith [hu.2]))
    (convex_Icc x y) (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  exact (le_abs_self _).trans h

/-- The drop during the sweep is positive and its average speed over
any subinterval is at most 2Y/q. -/
theorem sweep_drop (n d : ℕ) [NeZero n] (B : ℝ) {Y q a s t : ℝ}
    (hq : 0 < q) (hs : a ≤ s) (hst : s < t) (ht : t ≤ a+q*Y) :
    0 < program n d B Y q a s - program n d B Y q a t ∧
    program n d B Y q a s - program n d B Y q a t ≤ (2*Y/q)*(t-s) := by
  have h1 := coordinate_range hq (show s ∈ Set.Icc a (a+q*Y) from ⟨hs,hst.le.trans ht⟩)
  have h2 := coordinate_range hq (show t ∈ Set.Icc a (a+q*Y) from ⟨hs.trans hst.le,ht⟩)
  have hlt : coordinate Y q a t < coordinate Y q a s :=
    sub_lt_sub_left (div_lt_div_of_pos_right (sub_lt_sub_right hst a) hq) _
  rw [program_last _ _ _ _ _ hs,program_last _ _ _ _ _ (hs.trans hst.le)]
  refine ⟨sub_pos.mpr (coupling_strict n d h2.1 h1.1 hlt),
    (coupling_move n d h2.1 hlt.le).trans ?_⟩
  calc
    _ ≤ 2*Y*(coordinate Y q a s - coordinate Y q a t) :=
      mul_le_mul_of_nonneg_right (by linarith [h1.2]) (sub_nonneg.mpr hlt.le)
    _ = _ := by unfold coordinate; ring

/-- A linear ramp loses exactly B/a per unit time. -/
theorem ramp_drop (n d : ℕ) [NeZero n] (B Y q : ℝ) {a s t : ℝ}
    (hs : s ≤ a) (ht : t ≤ a) :
    program n d B Y q a s - program n d B Y q a t = B/a*(t-s) := by
  rw [program_first _ _ _ _ _ hs,program_first _ _ _ _ _ ht]
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
