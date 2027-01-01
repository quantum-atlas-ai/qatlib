/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Segments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A continuous entrance and two different coordinate speeds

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

/-- The middle interval uses the inverse speed q from Y down to Z.
At time b the final interval starts from Z with inverse speed Q. -/
structure Joined (n d : ℕ) [NeZero n] (B Y Z q Q a b : ℝ) (γ : ℝ → ℝ) : Prop where
  /-- Positive offset above the sweep. -/
  offset : 0 < B
  /-- Positive duration of the initial ramp. -/
  ramp : 0 < a
  /-- Positive first inverse speed. -/
  fast : 0 < q
  /-- Positive second inverse speed. -/
  slow : 0 < Q
  /-- A positive switching coordinate. -/
  cutoff : 0 < Z
  /-- The first sweep is allowed to be empty. -/
  order : Z ≤ Y
  /-- Time when the speed changes. -/
  split : b = a+q*(Y-Z)
  /-- One continuous rate for all three intervals. -/
  continuous : Continuous γ
  /-- Entrance to the first coordinate sweep. -/
  early : ∀ u ∈ Set.Icc 0 a, γ u = coupling n d Y + B/a*(a-u)
  /-- The part above the switching coordinate. -/
  middle : ∀ u ∈ Set.Icc a b, γ u = coupling n d (coordinate Y q a u)
  /-- The part below the switching coordinate. -/
  late : ∀ u ∈ Set.Icc b (b+Q*Z), γ u = coupling n d (coordinate Z Q b u)

variable {B Y Z q Q a b : ℝ} {γ : ℝ → ℝ}

/-- The coordinate exactly at the change of speed. -/
theorem coord_join (hq : 0 < q) (hb : b = a+q*(Y-Z)) : coordinate Y q a b = Z := by
  rw [coordinate,hb,add_sub_cancel_left,mul_div_cancel_left₀ _ hq.ne',sub_sub_cancel]

/-- Construct the whole continuous hopping rate with a single real
clock and no dependence on the marked vertex. -/
theorem joined_exists (n d : ℕ) [NeZero n] (hb : 0 < B) (ha : 0 < a)
    (hq : 0 < q) (hQ : 0 < Q) (hz : 0 < Z) (hzy : Z ≤ Y) (ht : b = a+q*(Y-Z)) :
    ∃ γ, Joined n d B Y Z q Q a b γ := by
  have hab : a ≤ b := by
    rw [ht]
    exact le_add_of_nonneg_right (mul_nonneg hq.le (sub_nonneg.mpr hzy))
  let θ := fun t => coordinate Y q a (min (max a t) b) - (max b t-b)/Q
  let γ := fun t => coupling n d (θ t) + B/a*max (a-t) 0
  have he : Continuous θ := ((coordinate_continuous Y q a).comp
    ((continuous_const.max continuous_id').min continuous_const)).sub
      (((continuous_const.max continuous_id').sub continuous_const).div_const _)
  refine ⟨γ,hb,ha,hq,hQ,hz,hzy,ht,?_,?_,?_,?_⟩
  · exact ((coupling_continuous n d).comp he).add
      (continuous_const.mul ((continuous_const.sub continuous_id').max continuous_const))
  · intro u hu
    unfold γ θ
    rw [max_eq_left hu.2,min_eq_left hab,coordinate_start,max_eq_left (hu.2.trans hab),
      sub_self,zero_div,sub_zero,max_eq_left (sub_nonneg.mpr hu.2)]
  · intro u hu
    unfold γ θ
    rw [max_eq_right hu.1,min_eq_left hu.2,max_eq_left hu.2,sub_self,zero_div,sub_zero,
      max_eq_right (sub_nonpos.mpr hu.1),mul_zero,add_zero]
  · intro u hu
    unfold γ θ
    rw [max_eq_right (hab.trans hu.1),min_eq_right hu.1,coord_join hq ht,
      max_eq_right hu.1,max_eq_right (sub_nonpos.mpr (hab.trans hu.1)),mul_zero,add_zero]
    rfl

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
