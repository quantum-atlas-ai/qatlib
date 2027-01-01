/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Phase
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.CouplingRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# One continuous schedule with a large initial coupling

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

/-- The rate starts a distance B above the sweep, descends linearly
until time a and follows the affine-coordinate prescription thereafter.
Only values between time zero and the terminal time are used. -/
def program (n d : ℕ) [NeZero n] (B Y q a t : ℝ) :=
  coupling n d (coordinate Y q a (max a t)) + B/a * max (a-t) 0

/-- The two segments share their boundary value and form a continuous
Hamiltonian schedule. -/
theorem program_continuous (n d : ℕ) [NeZero n] (B Y q a : ℝ) :
    Continuous (program n d B Y q a) := by
  unfold program
  exact ((coupling_continuous n d).comp ((coordinate_continuous Y q a).comp
    (continuous_const.max continuous_id'))).add
      (continuous_const.mul ((continuous_const.sub continuous_id').max continuous_const))

/-- The first segment is a linear descent. -/
theorem program_first (n d : ℕ) [NeZero n] (B Y q : ℝ) {a t : ℝ} (ht : t ≤ a) :
    program n d B Y q a t = coupling n d Y + B/a*(a-t) := by
  rw [program,max_eq_left ht,coordinate_start,max_eq_left (sub_nonneg.mpr ht)]

/-- The second segment is the ground-state sweep. -/
theorem program_last (n d : ℕ) [NeZero n] (B Y q : ℝ) {a t : ℝ} (ht : a ≤ t) :
    program n d B Y q a t = coupling n d (coordinate Y q a t) := by
  rw [program,max_eq_right ht,max_eq_right (sub_nonpos.mpr ht),mul_zero,add_zero]

/-- The initial offset B can be chosen arbitrarily large. -/
theorem program_start (n d : ℕ) [NeZero n] (B Y q : ℝ) {a : ℝ} (ha : 0 < a) :
    program n d B Y q a 0 = coupling n d Y + B := by
  rw [program_first _ _ _ _ _ ha.le,sub_zero,div_mul_cancel₀ _ ha.ne']

/-- The oracle remains at unit strength when hopping reaches zero. -/
theorem program_end (n d : ℕ) [NeZero n] (B a : ℝ) {Y q : ℝ} (hy : 0 ≤ Y) (hq : 0 < q) :
    program n d B Y q a (a+q*Y) = 0 := by
  rw [program_last _ _ _ _ _ (le_add_of_nonneg_right (mul_nonneg hq.le hy)),
    coordinate_end _ _ hq,coupling_zero]

/-- The ground coordinate never falls below Y during the entire ramp. -/
theorem ramp_coordinate (n d : ℕ) [NeZero n] {B Y a t : ℝ}
    (hb : 0 ≤ B) (hy : 0 ≤ Y) (ha : 0 < a) (ht : t ≤ a) (q : ℝ) :
    ∃ u, Y ≤ u ∧ coupling n d u = program n d B Y q a t := by
  refine coupling_surjective n d hy ?_
  rw [program_first _ _ _ _ _ ht]
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hb ha.le) (sub_nonneg.mpr ht))

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
