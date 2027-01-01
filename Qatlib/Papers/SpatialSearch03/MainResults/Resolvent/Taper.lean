/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.InfiniteVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial regularization of the singular reciprocal by dyadic doubling

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset
open Filter
open scoped Topology

variable {x : ℝ}

/-- Normalized Fejér kernel as a polynomial in x=sin²(θ/2).
The recursion is used also at x=0. -/
def taper : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j+1, x => taper j x * (1 - ((2:ℝ)^j)^2 * x * taper j x)

/-- Polynomial quotient of one minus the taper by x, with its continuous value at zero. -/
def quotient : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j+1, x => quotient j x + ((2:ℝ)^j)^2 * (taper j x)^2

theorem quotient_identity (j : ℕ) (x : ℝ) : x * quotient j x = 1 - taper j x := by
  induction j with
  | zero => simp [taper,quotient]
  | succ j ih =>
    rw [quotient,taper,mul_add,ih]
    ring

theorem taper_range (j : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ taper j x ∧ taper j x ≤ 1 ∧ ((2:ℝ)^j)^2 * x * taper j x ≤ 1 := by
  induction j with
  | zero => simp [taper,h1]
  | succ j ih =>
    obtain ⟨hp,hu,hb⟩ := ih
    have hn : 0 ≤ ((2:ℝ)^j)^2 * x * taper j x := by positivity
    rw [taper]
    refine ⟨mul_nonneg hp (sub_nonneg.mpr hb),
      (mul_le_of_le_one_right hp (sub_le_self _ hn)).trans hu,?_⟩
    rw [pow_succ (2:ℝ) j]
    linarith [sq_nonneg (1 - 2 * (((2:ℝ)^j)^2 * x * taper j x))]

theorem taper_decreases (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Antitone (fun j => taper j x) := by
  apply antitone_nat_of_succ_le
  intro j
  have h := (taper_range j h0 h1).1
  rw [taper]
  exact mul_le_of_le_one_right h (sub_le_self _ (by positivity))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
