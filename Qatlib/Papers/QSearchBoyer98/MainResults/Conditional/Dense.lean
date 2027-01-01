/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Cross
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite precritical cases at larger doubled-angle sine
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}
variable {p : Parameters}

theorem raw_size (p : Parameters) (i : ℕ) :
    size p (nominal p i) = ⌈(6/5:ℝ)^i⌉₊ := by
  rw [size,nominal,mul_div_cancel_right₀ _ (scale_pos p).ne']

private theorem first (p : Parameters) : sunk p (nominal p 0) = 0 := by
  rw [sunk,raw_size]
  norm_num [moment]

private theorem pair (hs : scale p < 5/6) {i : ℕ}
    (h₁ : 1 ≤ i) (h₂ : i ≤ 3) :
    sunk p (nominal p i) ≤ scale p/2 := by
  have hh : size p (nominal p i) = 2 := by
    rw [raw_size,Nat.ceil_eq_iff (by decide)]
    interval_cases i <;> norm_num
  have hr : reject p 1 ≤ reject p 0 := by
    have he := Real.cos_le_cos_of_nonneg_of_le_pi p.pos.le
      (show 3*p.angle ≤ pi by linarith [early_angle hs]) (by linarith [p.pos])
    norm_num [reject]
    linarith
  rw [sunk,hh,div_le_iff₀ (mass_pos p (by decide))]
  simp only [mass,moment,Finset.sum_range_succ,Finset.sum_range_zero]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hr (scale_pos p).le]

private theorem triple (hs : scale p < 1/2) :
    sunk p (nominal p 4) ≤ scale p := by
  have hh : size p (nominal p 4) = 3 := by
    rw [raw_size,Nat.ceil_eq_iff (by decide)]
    norm_num
  have hr : reject p 2 ≤ reject p 0 := by
    have he := Real.cos_le_cos_of_nonneg_of_le_pi p.pos.le
      (show 5*p.angle ≤ pi by linarith [sixth hs,p.pos]) (by linarith [p.pos])
    norm_num [reject]
    linarith
  rw [sunk,hh,div_le_iff₀ (mass_pos p (by decide))]
  simp only [mass,moment,Finset.sum_range_succ,Finset.sum_range_zero]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hr (scale_pos p).le]

/-- A real crossing at a larger scale has at most five preceding
windows. For the last of the five the angle is necessarily smaller. -/
theorem past_dense {L : ℕ} (h : Crossing p L) (hs : 0.41 ≤ scale p) :
    past p L < 1.5 := by
  have hb : L ≤ 5 := by
    by_contra! he
    have ht := h.2 5 he
    unfold nominal at ht
    linarith
  by_cases h₁ : L ≤ 1
  · interval_cases L <;> norm_num [past,first]
  have hz : scale p < 5/6 := by
    have ht := h.2 1 (by omega)
    unfold nominal at ht
    linarith
  have h₁' := pair hz (by decide : 1 ≤ 1) (by decide)
  have h₂' := pair hz (by decide : 1 ≤ 2) (by decide)
  have h₃' := pair hz (by decide : 1 ≤ 3) (by decide)
  by_cases h₅ : L = 5
  · subst L
    have ht := h.2 4 (by decide)
    unfold nominal at ht
    have hf := triple (p := p) (by linarith)
    simp only [past,Finset.sum_range_succ,Finset.sum_range_zero,first]
    linarith
  have hl : 2 ≤ L := by omega
  have hu : L ≤ 4 := by omega
  interval_cases L <;> simp only [past,Finset.sum_range_succ,Finset.sum_range_zero,first] <;>
    linarith

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
