/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Signal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Two-sided multiplicative accuracy at a large observed bin
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive


/-- The factor used in Section 5, with a two-sided interpretation. -/
def factor (c : ℝ) := (1 + pi/c)^2

/-- This form has no division by the unknown count. -/
def Relative (N t : ℕ) (c : ℝ) (z : Fin P) : Prop :=
  t ≤ factor c * estimate N z ∧ estimate N z ≤ factor c * t

/-- An additive fraction of 3r/4 fits the two-sided factor (1+r)^2
for the full range 0 ≤ r ≤ 1. -/
theorem band {x y r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (hx : 0 ≤ x)
    (h : |y-x| ≤ 3*r*x/4) : x ≤ (1+r)^2*y ∧ y ≤ (1+r)^2*x := by
  obtain ⟨hl,hh⟩ := abs_le.mp h
  constructor
  · have hs : (1-3*r/4)*x ≤ y := by linarith only [hl]
    have he : 0 ≤ r*(1-r)*(5+3*r)*x := by
      have : 0 ≤ 1-r := sub_nonneg.mpr hu
      positivity
    linarith only [he,mul_le_mul_of_nonneg_left hs (sq_nonneg (1+r))]
  · linarith only [hh,mul_nonneg hr hx,mul_nonneg (sq_nonneg r) hx]

/-- At the threshold x ≥ k² the high-confidence radius is small in
relative terms. -/
theorem percent {x y c : ℝ} (hc : 4 ≤ c) (hk : 4*c ≤ k)
    (hx : (k:ℝ)^2 ≤ x)
    (h : |y^2 - x^2| ≤ 2*(pi*k)*x + (pi*k)^2) :
    x^2 ≤ factor c*y^2 ∧ y^2 ≤ factor c*x^2 := by
  have hc' : 0 < c := by linarith
  have hp : pi/c ≤ 1 := (div_le_one hc').mpr (by linarith [Real.pi_lt_four])
  have hn : 0 ≤ x := (sq_nonneg _).trans hx
  have hq : pi*k ≤ (pi/c)*x/4 := by
    have hj : 4*c*k ≤ x := by nlinarith only [hx,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
    field_simp
    linarith
  have hq' : pi*k ≤ x := by
    linarith only [hq,hn,mul_le_mul_of_nonneg_right hp hn]
  refine band (by positivity) hp (sq_nonneg _) (h.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hq hn,
    mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ pi*k)]

/-- A sufficiently large true signal converts the window to count units. -/
theorem relative {z : Fin P} {c : ℝ} (hN : 0 < N) (hP : 0 < P)
    (hc : 4 ≤ c) (hk : 4*c ≤ k) (hx : (k:ℝ)^2 ≤ signal N t P)
    (hz : z ∈ good N t P k) : Relative N t c z := by
  obtain ⟨hl,hu⟩ := percent hc hk hx (scaled hN hP hz)
  rw [signal_sq,observed_sq hN,mul_left_comm (factor c)] at hl hu
  have hp : (0:ℝ) < (P:ℝ)^2/N := by positivity
  exact ⟨le_of_mul_le_mul_left hl hp,le_of_mul_le_mul_left hu hp⟩

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
