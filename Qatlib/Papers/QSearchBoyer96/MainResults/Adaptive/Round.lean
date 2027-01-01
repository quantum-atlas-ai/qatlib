/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Two accurate physical labels recover the exact count at c ≥ 14
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}


variable {c : ℝ} {z : Fin (first N c)} {w : Fin (nextSize N c z)}

/-- The count estimate in the second pass lies strictly within half a unit.
The two labels come from nested dyadic grids even when the second register
is smaller. For zero marked items the second pass is exact by itself. -/
theorem half (hN : 0 < N) (ht : t ≤ N) (hc : 14 ≤ c)
    (hz : z ∈ close (first N c) (phase N t))
    (hw : w ∈ close (nextSize N c z) (phase N t)) :
    |estimate N w - t| < 1/2 := by
  by_cases h : t = 0
  · subst t
    have hp := (sizes N c z).2
    rw [zero_count N (by omega) hw]
    norm_num
  have hs : 1 ≤ sqrt t := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  have h₁ := (accuracy hN ht hz).trans (first_bound N c hc)
  have hj : |sqrt (estimate N w) - sqrt (estimate N z)| ≤
      max allowance (tolerance N (nextSize N c z)) :=
    (joint N hz hw).trans (max_le_max (first_bound N c hc) le_rfl)
  have hv := combined hs (Real.sqrt_nonneg (estimate N z))
    (Real.sqrt_nonneg (estimate N w)) (by linarith only [(abs_le.mp h₁).1])
    (accuracy hN ht hw) (next_bound N c hc z) (by linarith only [(abs_le.mp hj).2])
  rw [Real.sq_sqrt (nonnegative _ _), Real.sq_sqrt (Nat.cast_nonneg _)] at hv
  exact hv

/-- Postprocess the measured label by ordinary nearest-integer rounding. -/
def rounded (N : ℕ) (w : Fin P) : ℤ := ⌊estimate N w + 1/2⌋

/-- On the two-window event the reported integer is the marked cardinality. -/
theorem round_eq (hN : 0 < N) (ht : t ≤ N) (hc : 14 ≤ c)
    (hz : z ∈ close (first N c) (phase N t))
    (hw : w ∈ close (nextSize N c z) (phase N t)) :
    rounded N w = t := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (half hN ht hc hz hw)
  rw [rounded, Int.floor_eq_iff, Int.cast_natCast]
  constructor <;> linarith

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
