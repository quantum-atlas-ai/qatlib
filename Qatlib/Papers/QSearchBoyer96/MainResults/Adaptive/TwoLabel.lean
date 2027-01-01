/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Error below half a count without replacing the first measurement
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

/-- Even if the second angular resolution is coarser than the allowance,
the estimated amplitude that led to this choice must itself be small. -/
theorem coarse {s u v r : ℝ} (hs : 1 ≤ s) (hv : 0 ≤ v)
    (hu : s ≤ u + allowance) (hr : allowance ≤ r)
    (hc : r * u ≤ allowance) (hj : v ≤ u + r) :
    v^2 - s^2 < 1/2 := by
  have hp := small.1.trans_le hr
  have hr' : r ≤ 1 := by
    by_contra! h
    have h' : allowance < u := by linarith only [hu,hs,small.2.1]
    have ht := lt_mul_of_one_lt_left (small.1.trans h') h
    linarith only [hc,ht,h']
  have hle : v ≤ 1 + allowance := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hc,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr'),
      mul_le_mul_of_nonneg_left hj hp.le]
  linarith only [pow_le_pow_left₀ hv hle 2,pow_le_pow_left₀ zero_le_one hs 2,small.2.2.1]

/-- Let s be the true square root of the count, u and v the square
roots of the two reported estimates, and r the second angular tolerance.
The joint inequality comes from the common dyadic grids. -/
theorem combined {s u v r : ℝ} (hs : 1 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : s ≤ u + allowance) (h₂ : |v-s| ≤ r) (hc : r*u ≤ allowance)
    (hj : v ≤ u + max allowance r) : |v^2 - s^2| < 1/2 := by
  have hp : 0 ≤ s := zero_le_one.trans hs
  obtain ⟨hl,hh⟩ := abs_le.mp h₂
  refine abs_lt.mpr ⟨?_,?_⟩
  · linarith only [half_gap hp hv hu h₁ (by linarith only [hl] : s - v ≤ r) hc]
  · rcases le_total r allowance with he|he
    · rw [max_eq_left he] at hj
      exact half_gap hv hp hu hj hh hc
    · rw [max_eq_right he] at hj
      exact coarse hs hv h₁ he hc hj

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
