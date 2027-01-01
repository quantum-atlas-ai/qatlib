/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Power-of-two register sizes for the search schedules of Section 5
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

/-- Least power of two covering x and the two-label minimum. -/
def dyadic (x : ℝ) : ℕ := 2 ^ Nat.clog 2 (max 2 ⌈x⌉₊)

/-- The grid has a positive integral register width even at zero estimate. -/
theorem shape (x : ℝ) : ∃ j : ℕ, dyadic x = 2^j := ⟨_,rfl⟩

/-- Every selected grid supports the Fourier sampler. -/
theorem two_le (x : ℝ) : 2 ≤ dyadic x :=
  (le_max_left _ _).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

/-- The register size is at least the requested precision. -/
theorem covers (x : ℝ) : x ≤ dyadic x :=
  (Nat.le_ceil x).trans (Nat.cast_le.mpr ((le_max_right _ _).trans
    (Nat.le_pow_clog (by decide : 1 < 2) _)))

/-- No larger grid is selected when a given power already suffices. -/
theorem least {x : ℝ} {j : ℕ} (h : 2 ≤ 2^j) (hx : x ≤ ((2^j:ℕ):ℝ)) :
    dyadic x ≤ 2^j := by
  exact Nat.pow_le_pow_right (by decide)
    (Nat.clog_le_of_le_pow (max_le h (Nat.ceil_le.mpr hx)))

/-- Above the two-label minimum the extra factor from rounding is
strictly less than two. -/
theorem dyadic_lt {x : ℝ} (hx : 2 ≤ x) : (dyadic x : ℝ) < 2*x := by
  have hc : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil x)
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < ⌈x⌉₊ by omega)
  have hj : 0 < Nat.clog 2 ⌈x⌉₊ := Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) |>.mpr
    (by simp; omega)
  rw [dyadic,max_eq_right hc,show Nat.clog 2 ⌈x⌉₊ =
    (Nat.clog 2 ⌈x⌉₊).pred + 1 from (Nat.succ_pred_eq_of_pos hj).symm,pow_succ']
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_lt_mul_of_pos_left (Nat.lt_ceil.mp hp) (by norm_num)

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
