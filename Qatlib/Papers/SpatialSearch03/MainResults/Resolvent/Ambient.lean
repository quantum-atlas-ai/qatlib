/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Guarantee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite tests for a whole interval of couplings

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix Claims
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ B D g : ℝ}

/-- Dimension constants independent of the side length. -/
def bound (d : ℕ) : ℝ :=
  2 + 16 * d + 32 * (d : ℝ)^2 + (3^(d+1) + 1) / 16 +
    (4 * 3^d + 1) / 256 + 4 * logFactor

theorem bound_ge (d : ℕ) : 1 ≤ bound d := by
  unfold bound
  linarith [logFactor_pos,Nat.cast_nonneg (α := ℝ) d, sq_nonneg (d : ℝ),
    show (0 : ℝ) ≤ 3^d by positivity,show (0 : ℝ) ≤ 3^(d+1) by positivity]

/-- Moment conditions that do not involve the chosen coupling. -/
structure Ambient (n d : ℕ) [NeZero n] (g D : ℝ) : Prop where
  c : 1 ≤ D
  gpos : 1 ≤ g
  first_lo : 2 ≤ D * latSum1 n d
  first_hi : latSum1 n d + 1 ≤ D
  second_lo : g ≤ D * latSum2 n d
  second_hi : latSum2 n d ≤ D * g

theorem first_range (hn : 1 < n) (hd : 4 ≤ d) :
    2 ≤ bound d * latSum1 n d ∧ latSum1 n d + 1 ≤ bound d := by
  have hd' : 0 < d := by omega
  have : NeZero d := ⟨hd'.ne'⟩
  have h1 := latSum1_ge_eighth hn hd'
  have h2 := latSum1_le (d := d) (NeZero.pos n) (by omega)
  have h3 : 16 * (d : ℝ) ≤ bound d := by
    unfold bound
    linarith [sq_nonneg (d : ℝ),logFactor_pos,show (0 : ℝ) ≤ 3^d by positivity,
      show (0 : ℝ) ≤ 3^(d+1) by positivity]
  constructor
  · refine le_trans ?_ (mul_le_mul h3 h1 (by positivity) (zero_le_one.trans (bound_ge d)))
    exact le_of_eq (by field_simp; ring)
  · unfold bound
    linarith [Nat.cast_nonneg (α := ℝ) d,sq_nonneg (d : ℝ),logFactor_pos,
      show (0 : ℝ) ≤ 3^d by positivity]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
