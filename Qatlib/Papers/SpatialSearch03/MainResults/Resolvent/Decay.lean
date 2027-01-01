/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Taper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Decay away from zero and the polynomial value at the origin

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset
open Filter
open scoped Topology

variable {x : ℝ}

theorem taper_limit (hx : 0 < x) (h1 : x ≤ 1) :
    Tendsto (fun j => taper j x) atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => (4:ℝ)^j * x) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).atTop_mul_const hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ht.inv_tendsto_atTop (fun j => (taper_range j hx.le h1).1) ?_
  intro j
  have h := (taper_range j hx.le h1).2.2
  change taper j x ≤ ((4:ℝ)^j*x)⁻¹
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm (taper _ _)]
  rw [← pow_mul,mul_comm j, pow_mul] at h
  norm_num at h
  exact h

theorem quotient_bounds (j : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ quotient j x ∧ quotient j x ≤ ((2:ℝ)^j)^2 := by
  induction j with
  | zero => simp [quotient]
  | succ j ih =>
    obtain ⟨hp,hu⟩ := ih
    have h := taper_range j h0 h1
    have hb : (taper j x)^2 ≤ 1 := by simpa using pow_le_pow_left₀ h.1 h.2.1 2
    rw [quotient,pow_succ (2:ℝ) j]
    exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg ((2:ℝ)^j))]⟩

/-- The regularized reciprocal, with the d-th power of the taper in its error. -/
def regular (d j : ℕ) (x : ℝ) :=
  (4 * (d : ℝ))⁻¹ * (quotient j x * ∑ i ∈ range d, taper j x ^ i)

theorem regular_identity (d j : ℕ) [NeZero d] (x : ℝ) :
    4 * (d:ℝ) * x * regular d j x = 1 - taper j x ^ d := by
  have h : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [regular]
  calc
    _ = (∑ i ∈ range d, taper j x ^ i) * (x * quotient j x) := by field_simp
    _ = _ := by rw [quotient_identity,geom_sum_mul_neg]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
