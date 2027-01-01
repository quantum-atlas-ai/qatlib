/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Preference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounds on both changes of coordinates near the critical minimum
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open Bifurcation
variable {x : ℝ}

/-- The change of displacement scale is positive on the open interval. -/
theorem factor_pos (hu : u ∈ Set.Ioo (0:ℝ) 1) (hz : 0 ≤ z) : 0 < factor u z :=
  div_pos (by positivity) (add_pos_of_pos_of_nonneg (sqrt_pos.mpr hu.1) (by positivity))

/-- The squared displacement conversion at the first well has no square roots. -/
theorem factor_square (hx : 0 < x) (hy : 0 ≤ y) :
    factor (home x) y^2 = (1+y^2)^2*(1+x^2)/(x+y)^2 := by
  have hu := home_open hx
  have he := sub_eq_zero.mp (dev_home hx.le)
  have ht : 1-home x = 1/(1+x^2) := by
    rw [home];field_simp;ring
  rw [factor,div_pow,he,← add_mul,mul_pow,sq_sqrt (sub_nonneg.mpr hu.2.le),ht]
  have hh := add_pos_of_pos_of_nonneg hx hy
  field_simp

/-- Bounds for both distance conversions on the first well throughout
the small-separation regime. -/
theorem Twin.factors (h : Twin s x y) (hd : home y-home x ≤ 1/8) :
    factor (home x) x^2 ≤ 25/8 ∧ factor (home x) y^2 ≤ 13/5 := by
  have hx := h.pos
  have hy := hx.trans_le h.order
  obtain ⟨_,hy',ha⟩ := h.close hd
  have hh : 1+x^2 ≤ 5/4 := by
    linarith only [pow_le_pow_left₀ hx.le h.bounds.2.2 2]
  have hh' : 1+y^2 ≤ 89/64 := by
    linarith only [pow_le_pow_left₀ hy.le hy' 2]
  have ht := sub_eq_zero.mp (dev_home hx.le)
  constructor
  · rw [factor,div_pow,← ht,← two_mul,mul_pow,sq_sqrt (home_open hx).1.le,
      div_le_iff₀ (by have := (home_open hx).1;positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) hh 2,ha]
  rw [factor_square hx hy.le,div_le_iff₀ (by positivity)]
  have he := mul_le_mul (pow_le_pow_left₀ (by positivity) hh' 2) hh (by positivity)
    (by positivity)
  linarith only [he,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 97/100) h.bounds.2.1 2]

/-- A rational bound on the two-well coefficient independent of the separation. -/
theorem Twin.coefficient (h : Twin s x y) : splitK s x y ≤ (7/10)*s := by
  have hx := h.pos
  have hy := hx.trans_le h.order
  rw [splitK,div_le_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 97/100) h.bounds.2.1 3
  linarith only [mul_le_mul_of_nonneg_left h.bounds.1 h.time.1,
    mul_le_mul_of_nonneg_left he h.time.1,h.time.1]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
