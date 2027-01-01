/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DirectPrinted

@[expose] public section

/-!
# One explicit sufficient pass count for the uniform precision estimate

The choice accounts separately for the repeated-interaction error and
the two numerical tests used in the work bound. Rounding increases the
maximum by less than one pass.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Qatlib.Papers.RepeatedLind23.MainResults.Execution

variable {m n : ℕ} {t C ε : ℝ}

/-- Unrounded pass count. The last two terms cover the precision tests. -/
def requested (m : ℕ) (t C ε : ℝ) :=
  max (max t (t^2*C/(ε/2))) (max (Real.log (1/ε) / 4) (m*ε/4))

/-- A sufficient count for arbitrary masses and any number of baths. -/
def passCount (m : ℕ) (t C ε : ℝ) := ⌈requested m t C ε⌉₊

/-- The chosen integer and every larger count meet both the collision
threshold and the work comparison tests. -/
theorem pass_spec (hs : passCount m t C ε ≤ n) :
    Thermal.rounds t C (ε/2) ≤ n ∧ Fits m n ε := by
  have h : requested m t C ε ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hs)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  exact ⟨Nat.ceil_le.mpr h₁,by linarith,by linarith⟩

/-- The effects of the extra numerical tests and integer rounding remain
explicit. At fixed physical parameters the count is at most a constant
times the inverse error. -/
theorem pass_bound (m : ℕ) (ht : 0 < t) (hc : 0 ≤ C) (he : 0 < ε) (he' : ε ≤ 1) :
    (passCount m t C ε : ℝ) < requested m t C ε + 1 ∧
      (passCount m t C ε : ℝ) < (t + 2*t^2*C + m + 2) / ε := by
  have h : 0 ≤ requested m t C ε := ht.le.trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hi : (passCount m t C ε : ℝ) < requested m t C ε + 1 := Nat.ceil_lt_add_one h
  have hε : 1 ≤ 1/ε := (one_le_div he).2 he'
  have ht' : t ≤ t/ε := le_div_self ht.le he he'
  have hm' : m*ε/4 ≤ (m : ℝ)/ε := by
    have h₁ := le_div_self (Nat.cast_nonneg (α := ℝ) m) he he'
    have h₂ := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) m) he'
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1/ε by positivity)
  have hq : t^2*C/(ε/2) = 2*t^2*C/ε := by ring
  have ha : requested m t C ε ≤ t/ε + 2*t^2*C/ε + m/ε + 1/ε := by
    have h₁ : 0 ≤ t/ε := by positivity
    have h₂ : 0 ≤ 2*t^2*C/ε := by positivity
    have h₃ : 0 ≤ (m : ℝ)/ε := by positivity
    unfold requested
    simp only [max_le_iff]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  refine ⟨hi,hi.trans_le ?_⟩
  simp only [add_div]
  rw [show (2:ℝ)/ε = 1/ε + 1/ε by ring]
  linarith

/-- On the domain of the printed logarithmic factor the requested error is
strictly less than one. -/
theorem accuracy_range (he : 0 < ε) (hL : 1 < Real.log (1/ε)) : ε ≤ 1 := by
  by_contra! h
  have h' : 1 / ε ≤ 1 := (div_le_one he).2 h.le
  linarith [Real.log_nonpos (by positivity : 0 ≤ 1/ε) h']

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
