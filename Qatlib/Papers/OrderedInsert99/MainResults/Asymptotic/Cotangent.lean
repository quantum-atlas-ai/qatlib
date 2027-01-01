/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic.Mesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pairing the full reciprocal sine sum with half-angle cotangents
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



/-- The ordinary cotangent away from the endpoints. -/
def ratio (x : ℝ) := cos x / sin x

variable [NeZero n]

theorem complement (h : j < n) : mid n (n-1-j) = pi/2 - mid n j := by
  have hn := NeZero.pos n
  rw [mid, mid, Nat.cast_sub (by omega : j ≤ n-1),
    Nat.cast_sub hn, Nat.cast_one, ← extent n]
  ring

theorem pair_sum {x : ℝ} (h : x ∈ Ioo 0 (pi/2)) :
    ratio x + ratio (pi/2 - x) = 2 * (sin (2*x))⁻¹ := by
  have hs := sin_positive (show x ∈ Ioc 0 (pi/2) from ⟨h.1,h.2.le⟩)
  have hx := h.1
  have hc := Real.cos_pos_of_mem_Ioo (show x ∈ Ioo (-(pi/2)) (pi/2) from
    ⟨by linarith [Real.pi_pos], h.2⟩)
  rw [ratio, ratio, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.sin_two_mul]
  field_simp
  linarith only [Real.sin_sq_add_cos_sq x]

theorem reciprocal_sum (n : ℕ) [NeZero n] :
    ∑ j ∈ range n, (sin (2 * mid n j))⁻¹ = ∑ j ∈ range n, ratio (mid n j) := by
  have h : (∑ j ∈ range n, (ratio (mid n j) + ratio (mid n (n-1-j)))) =
      ∑ j ∈ range n, 2 * (sin (2*mid n j))⁻¹ := by
    apply sum_congr rfl
    intro i hi
    rw [complement (mem_range.mp hi)]
    exact pair_sum (mid_interior (mem_range.mp hi))
  rw [sum_add_distrib, sum_range_reflect (fun j => ratio (mid n j)), ← mul_sum] at h
  linarith only [h]

theorem half_angle (n : ℕ) [NeZero n] :
    sinSum n = (∑ j ∈ range n, ratio (mid n j)) / n := by
  rw [sinSum, test_sum (NeZero.pos n) (fun i => (sin (pi * i / (2*n)))⁻¹),
    ← reciprocal_sum, one_div, mul_comm, div_eq_mul_inv]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mid, width]
  push_cast
  congr 2
  ring

theorem split_sum (n : ℕ) [NeZero n] :
    sinSum n = ((∑ j ∈ range n, remainder (mid n j)) / n) +
      (4/pi) * ∑ j ∈ range n, (2*(j:ℝ)+1)⁻¹ := by
  rw [half_angle, sum_div, sum_div, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hn := NeZero.pos n
  rw [ratio, remainder, sub_div]
  have h : (mid n i)⁻¹ / n = 4/pi*(2*(i:ℝ)+1)⁻¹ := by
    unfold mid width
    field_simp
    norm_num
  rw [h, sub_add_cancel]

end Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic
