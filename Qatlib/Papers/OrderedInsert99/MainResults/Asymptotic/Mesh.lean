/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic.Primitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Midpoint quadrature with a uniform finite error
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic

open scoped Classical
open Real (sqrt pi)

open Finset hiding pi
open Real (sin cos log eulerMascheroniConstant)
open Set (Ioo Ioc)

variable {n k j : ℕ}



/-- Mesh width for n equal parts of the quarter circle. -/
def width (n : ℕ) : ℝ := pi/(2*n)

/-- The main sum is sampled at the midpoints of the mesh. -/
def mid (n j : ℕ) : ℝ := (2*j + 1) * width n / 2

variable [NeZero n]

theorem width_pos (n : ℕ) [NeZero n] : 0 < width n := by
  have hn := NeZero.pos n
  unfold width
  positivity

theorem extent (n : ℕ) [NeZero n] : n * width n = pi/2 := by
  have hn := NeZero.pos n
  unfold width
  field_simp

theorem right_le (h : j < n) : ((j:ℝ)+1) * width n ≤ pi/2 := by
  rw [← extent n]
  apply mul_le_mul_of_nonneg_right _ (width_pos n).le
  exact_mod_cast h

theorem mid_interior (h : j < n) : mid n j ∈ Ioo 0 (pi/2) := by
  have hw := width_pos n
  unfold mid
  exact ⟨by positivity, by linarith only [right_le h, hw]⟩

theorem piece (h : j < n) :
    |width n * remainder (mid n j) -
      (primitive ((j+1:ℕ) * width n) - primitive (j * width n))| ≤
      width n * (remainder (j * width n) - remainder ((j+1:ℕ) * width n)) := by
  have hw := width_pos n
  have hi : mid n j ∈ Set.Icc (j * width n) (((j:ℝ)+1)*width n) := by
    unfold mid
    constructor <;> linarith only [hw]
  have he := local_error (by positivity) (by linarith only [hw]) (right_le h) hi
  rw [show ((j:ℝ)+1)*width n - j*width n = width n by ring] at he
  push_cast
  exact he

/-- The endpoint variations telescope even when n is odd. -/
theorem quadrature (n : ℕ) [NeZero n] :
    |width n * ∑ j ∈ range n, remainder (mid n j) - log (2/pi)| ≤ width n * (2/pi) := by
  let l := fun j : ℕ => j*width n
  have h := (abs_sum_le_sum_abs (fun j : ℕ => width n * remainder (mid n j) -
    (primitive (l (j+1))-primitive (l j))) (range n)).trans
    (sum_le_sum fun j hj => piece (mem_range.mp hj))
  rw [sum_sub_distrib, ← mul_sum,
    sum_range_sub (fun i => primitive (l i)), ← mul_sum,
    sum_range_sub' (fun i => remainder (l i))] at h
  have hl : l n = pi/2 := extent _
  have hz : l 0 = 0 := by simp [l]
  rw [hl, hz, primitive_ends.1, primitive_ends.2, endpoints.1, endpoints.2] at h
  rw [sub_zero, zero_sub, neg_div, neg_neg] at h
  exact h

end Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic
