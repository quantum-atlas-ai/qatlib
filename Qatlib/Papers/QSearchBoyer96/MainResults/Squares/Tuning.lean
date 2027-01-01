/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Squares.Alignment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A quantitative discrepancy estimate for an unknown perfect-square count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Squares

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive


/-- For b² marked items the scaled true phase is within O(b³/M) of
the integer b, where M is the padded table size. -/
theorem tune {p y b : ℝ} (hp : 0 ≤ p) (hy : 0 < y) (hb : 1 ≤ b)
    (hby : b ≤ y) (hl : p/y ≤ pi) (hu : pi - p/y ≤ pi/y^2) :
    |p * Real.arcsin (b/y) - pi*b| ≤ 8*b^3/y^2 := by
  have hb' : 0 ≤ b := by linarith
  obtain ⟨ha,hd⟩ := arc (div_nonneg hb' hy.le) ((div_le_one hy).mpr hby)
  have hi : p*(b/y) = p/y*b := by ring
  have he : p*(2*(b/y)^3) = 2*(p/y)*b^3/y^2 := by ring
  have hl' : p*(b/y) ≤ pi*b := by rw [hi];gcongr
  have hh : p*(2*(b/y)^3) ≤ 8*b^3/y^2 := by
    rw [he]
    gcongr
    linarith only [hl,Real.pi_lt_four]
  have hb₃ : b ≤ b^3 := by
    have hq : 1 ≤ b^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hq hb']
  have hn : (pi-p/y)*b ≤ 8*b^3/y^2 := by
    refine (mul_le_mul_of_nonneg_right hu hb').trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    linarith [Real.pi_lt_four]
  exact abs_le.mpr ⟨by linarith only [hi,hn,mul_le_mul_of_nonneg_left ha hp],
    by linarith only [hh,hl',mul_le_mul_of_nonneg_left hd hp]⟩

/-- An explicit angular error bound in terms of the original table size. -/
theorem discrepancy {b : ℕ} (hb : 0 < b) (ht : b^2 ≤ N) :
    |pi * ((width N:ℝ) * phase (population N) (b^2) - b)| ≤ 8*(b:ℝ)^3/N := by
  have hN : 0 < N := lt_of_lt_of_le (by positivity) ht
  have hm := positive_size N
  have hx : (b:ℝ) ≤ sqrt (population N) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast ht.trans (larger N).le
  have hu := aligned N
  have hr : sqrt (population N)^2 = population N := Real.sq_sqrt (by positivity)
  have h := tune (p := width N) (by positivity) (by positivity)
    (by exact_mod_cast hb : (1:ℝ) ≤ b) hx hu.1 (by rw [hr];exact hu.2)
  rw [hr] at h
  rw [phase,Nat.cast_pow,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
  rw [show pi*((width N:ℝ)*(Real.arcsin ((b:ℝ)/sqrt (population N))/pi)-b) =
    width N*Real.arcsin ((b:ℝ)/sqrt (population N))-pi*b by field_simp]
  exact h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Nat.cast_le.mpr (larger N).le))

end Qatlib.Papers.QSearchBoyer96.MainResults.Squares
