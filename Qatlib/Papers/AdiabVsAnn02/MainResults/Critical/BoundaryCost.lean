/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform bound on root-distance fluctuations near the terminal layer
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
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- The position is controlled by its square-root displacement and
the square of the small cotangent. -/
theorem position_bound (hu : u ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    u ≤ 2*dev u x^2+2*x^2 := by
  have he := sq_sqrt (sub_nonneg.mpr hu.2)
  unfold dev
  linarith only [sq_sqrt hu.1,congrArg (fun a => x^2*a) he,
    sq_nonneg (√u-2*x*√(1-u)),mul_nonneg (sq_nonneg x) hu.1]

/-- An upper estimate for the field at every nonnegative position. -/
theorem radial_linear (hs : s ∈ Set.Ico (0:ℝ) 1) (hu : 0 ≤ u) :
    radial s u ≤ 1-s+u := by
  have he := radial_increment hs.2 0 u
  have hh : radial s 0 = 1-s := by
    rw [radial,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,sqrt_sq
      (sub_nonneg.mpr hs.2.le)]
  rw [hh,sub_zero,abs_of_nonneg (mul_nonneg hs.1 hu)] at he
  exact he.trans (add_le_add le_rfl (mul_le_of_le_one_left hu hs.2.le))

private theorem absorb {c r N q : ℝ} (hc : 0 < c) (hN : 64 ≤ N*c)
    (hr : 0 ≤ r) (hq : q ≤ 10*c+2*r) (he : N*c*r ≤ 16*q) : N*r ≤ 320 := by
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_right hN hr,hq,he]

/-- Uniform estimate on square-root displacement from the moving first
minimum for every low layer satisfying explicit boundary inequalities. -/
theorem Twin.excursion_bound (h : Twin s x y) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hN : 64 ≤ N n*(1-s)) (hx : x/(1-s) < 2) (hk : 1/4 ≤ splitK s x y*dev u y^2)
    (he : N n*(valley s u-valley s (home x)) ≤ 4) :
    N n*dev u x^2 ≤ 320 := by
  have hc := sub_pos.mpr h.stop
  have hn := size_pos n
  have hh := h.form hu
  have hp := conjugate_pos h.time hu h.value
  rw [h.minima.1] at he
  apply absorb (c := 1-s) (q := conjugate s u (splitValue x y)) hc hN (sq_nonneg _)
  · have ht : valley s u-bottom s (splitValue x y) ≤ 1-s := by
      apply le_of_mul_le_mul_left _ hn
      linarith only [he,hN]
    rw [conjugate]
    have hb := pow_le_pow_left₀ h.pos.le ((div_lt_iff₀ hc).mp hx).le 2
    have hw := mul_le_of_le_one_right hc.le (sub_le_self (1:ℝ) h.time.1)
    linarith only [ht,hb,hw,position_bound hu x,radial_linear h.time hu.1]
  have hs := mul_le_mul_of_nonneg_right hk (mul_nonneg (mul_pos hn hc).le (sq_nonneg (dev u x)))
  linarith only [hs,mul_le_mul_of_nonneg_right he hp.le,congrArg (fun t => N n*t) hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
