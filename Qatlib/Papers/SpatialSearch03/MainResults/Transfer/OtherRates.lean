/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.Ceiling
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LineSignal
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LowDimension
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform vanishing of bare reverse fidelity below the marginal dimension

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We examine the reverse preparation proposed in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Transfer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n]

/-- Below four dimensions the product of the side and one-pass
success is bounded, uniformly over all real times and hopping rates. -/
def SideLimited (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) [NeZero n] (γ : ℝ) (w : V n d) (t : ℝ),
    success γ w t*n ≤ C

/-- The cycle estimate already has the desired side scaling. -/
theorem side_one : SideLimited 1 := by
  refine ⟨(12*boxFactor 1^2)^2,?_⟩
  intro n inst γ w t
  rw [mul_comm]
  exact line_probability γ w t

/-- The sign of energy conservation handles nonpositive rates in
all positive dimensions. -/
theorem side_nonpositive (hd : 0 < d) {γ : ℝ} (hg : γ ≤ 0)
    (w : V n d) (t : ℝ) : success γ w t*n ≤ 1 := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hn hd.ne') (sq_nonneg _)).trans
    (nonpositive_rate hg w t)

/-- Uniform estimate on the square torus. -/
theorem side_two : SideLimited 2 := by
  refine ⟨max 1 ((16*boxFactor 2^2)^2),?_⟩
  intro n inst γ w t
  rcases le_or_gt γ 0 with hg|hg
  · exact le_max_of_le_left (side_nonpositive (by decide) hg w t)
  apply le_max_of_le_right
  have hu : ‖signal γ w t‖ * Real.sqrt ((n:ℝ)^2) ≤ 16*boxFactor 2^2*Real.sqrt n := by
    apply (two_signal hg w t).trans
    linarith [mul_le_mul_of_nonneg_right (Sweep.log_le_root n) (sq_nonneg (boxFactor 2))]
  have hx := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (volume_pos n 2).le,Real.sq_sqrt (Nat.cast_nonneg n)] at hx
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ)<n)
  unfold success
  linarith

/-- Uniform estimate on the cubic lattice. -/
theorem side_three : SideLimited 3 := by
  refine ⟨max 1 ((22*boxFactor 3^2)^2),?_⟩
  intro n inst γ w t
  rcases le_or_gt γ 0 with hg|hg
  · exact le_max_of_le_left (side_nonpositive (by decide) hg w t)
  apply le_max_of_le_right
  have hx := pow_le_pow_left₀ (by positivity) (three_signal hg w t) 2
  rw [mul_pow,Real.sq_sqrt (volume_pos n 3).le,mul_pow] at hx
  apply le_of_mul_le_mul_right _ (volume_pos n 2)
  unfold success
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
