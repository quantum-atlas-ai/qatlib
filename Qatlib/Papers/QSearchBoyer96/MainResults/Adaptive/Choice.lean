/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Root
public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.TwoLabel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two linked Fourier register sizes driven by the first observation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

variable (N : ℕ) (c : ℝ)

/-- First precision c√N, rounded up to an admissible Fourier size. -/
def first := dyadic (c * sqrt N)

/-- The second precision is computed from z, never from the marked count.
A zero preliminary estimate selects the minimum two-label experiment. -/
def nextSize (z : Fin (first N c)) := dyadic (c * sqrt (estimate N z * N))

/-- Both experiments meet the sampler's minimum-size hypothesis. -/
theorem sizes (z : Fin (first N c)) : 2 ≤ first N c ∧ 2 ≤ nextSize N c z :=
  ⟨two_le _,two_le _⟩

/-- One-bin amplitude error at the first precision. -/
theorem first_bound (hc : 14 ≤ c) : tolerance N (first N c) ≤ allowance := by
  have hu := (covers (c * sqrt N))
  have hp : (0:ℝ) < (first N c : ℝ) := by
    exact_mod_cast (show 0 < first N c from lt_of_lt_of_le (by decide) (two_le _))
  rw [tolerance,← mul_div_assoc,mul_one,div_le_iff₀ hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu small.1.le)
  have h := small.2.2.2.le.trans (mul_le_mul_of_nonneg_left hc small.1.le)
  linarith only [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (N:ℝ))]

/-- The measured amplitude multiplies the second tolerance. Keeping this
product avoids dividing by the observed value when it is zero. -/
theorem next_bound (hc : 14 ≤ c) (z : Fin (first N c)) :
    tolerance N (nextSize N c z) * sqrt (estimate N z) ≤ allowance := by
  have hu : c * sqrt (estimate N z * N) ≤ nextSize N c z := covers _
  rw [Real.sqrt_mul (nonnegative N z)] at hu
  have hp : 0 < (nextSize N c z : ℝ) := by
    exact_mod_cast (show 0 < nextSize N c z from lt_of_lt_of_le (by decide) (sizes N c z).2)
  rw [tolerance,← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu small.1.le)
  have h := small.2.2.2.le.trans (mul_le_mul_of_nonneg_left hc small.1.le)
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ sqrt N * sqrt (estimate N z) by positivity)]

/-- A zero true count forces the label's squared sine to vanish on the
strict one-bin event. -/
theorem zero_count {z : Fin P} (hP : 0 < P) (hz : z ∈ close P (phase N 0)) :
    estimate N z = 0 := by
  obtain ⟨a,ha,he⟩ := (Finset.mem_filter.mp hz).2
  have hv : phase N 0 = 0 := by simp [phase]
  rw [hv,zero_sub,abs_neg,abs_div,abs_of_pos (by positivity : (0:ℝ) < P),
    div_lt_div_iff_of_pos_right (by positivity)] at ha
  have ht : |a| < (1:ℤ) := by exact_mod_cast ha
  have := abs_lt.mp ht
  have e : a = 0 := by omega
  simp [estimate,← he,e]

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
