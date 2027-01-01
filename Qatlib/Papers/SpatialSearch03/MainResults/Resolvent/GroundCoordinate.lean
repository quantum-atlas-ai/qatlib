/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FiniteResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The unique scaled root and the physical ground level

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

variable [NeZero n] {γ x y : ℝ}

theorem scaledLevel_strict (n : ℕ) [NeZero n] (hg : 0 < γ) :
    StrictMono (scaledLevel n γ) := by
  intro x y h
  have hn := NeZero.pos n
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left h (by positivity)) (by positivity)) hg

theorem finiteResponse_strict (n d : ℕ) [NeZero n] :
    StrictMonoOn (finiteResponse n d) (Set.Iio 0) := by
  intro x hx y hy h
  have hu := secular_strictMonoOn (d:=d) (γ:=(1:ℝ)) zero_lt_one (NeZero.pos n)
    (scaledLevel_neg (n:=n) zero_lt_one hx) (scaledLevel_neg (n:=n) zero_lt_one hy)
    (scaledLevel_strict n zero_lt_one h)
  rw [finiteResponse_exact n d zero_lt_one hx,finiteResponse_exact n d zero_lt_one hy,
    one_mul,one_mul]
  have hn := NeZero.pos n
  exact mul_lt_mul_of_pos_left (by linarith only [hu]) (by positivity)

/-- The normalized equation on the entire negative branch. -/
def GroundCoordinate (n d : ℕ) [NeZero n] (γ x : ℝ) : Prop :=
  x < 0 ∧ finiteResponse n d x = scaledDetuning n d γ

theorem groundCoordinate_iff (hg : 0 < γ) (hx : x < 0) :
    GroundCoordinate n d γ x ↔ secular γ n d (scaledLevel n γ x) = 1 := by
  have hn := NeZero.pos n
  have hp : 0 < (n:ℝ)^d / (n:ℝ)^2 * γ := by positivity
  rw [GroundCoordinate,and_iff_right hx,← sub_eq_zero,finiteResponse_balance n d hg hx,
    mul_eq_zero,or_iff_right hp.ne',sub_eq_zero]

theorem groundCoordinate_exists (n d : ℕ) [NeZero n] (hg : 0 < γ) :
    ∃! x, GroundCoordinate n d γ x := by
  obtain ⟨δ,hd,hf⟩ := ground_exists γ n d hg
  let x := -((n:ℝ)^2 * δ / (γ * (4 * π^2)))
  have hn := NeZero.pos n
  have hx : x < 0 := neg_neg_of_pos (by positivity)
  have he : scaledLevel n γ x = -δ := by unfold scaledLevel x;field_simp
  have hh : GroundCoordinate n d γ x := (groundCoordinate_iff hg hx).mpr (by rwa [he])
  refine ⟨x,hh,?_⟩
  intro y hy
  exact (finiteResponse_strict n d).injOn hy.1 hx (hy.2.trans hh.2.symm)

/-- The root is independent of the marked point. Every other physical level
is strictly positive, with no assumption on the multiplicities of the poles. -/
theorem GroundCoordinate.spectrum (h : GroundCoordinate n d γ x) (hg : 0 < γ)
    (w : V n d) :
    ∃ i, level γ w i = scaledLevel n γ x ∧ ∀ l, l ≠ i → 0 < level γ w l := by
  obtain ⟨z,i,hz,hr,hi,hj⟩ := ground_branch hg w
  have he := (groundCoordinate_iff hg h.1).mp h
  have hu := (secular_strictMonoOn (d:=d) hg (NeZero.pos n)).injOn
    (mul_neg_of_pos_of_neg hg hz) (scaledLevel_neg (n:=n) hg h.1) (hr.2.2.trans he.symm)
  exact ⟨i,hi.trans hu,hj⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
