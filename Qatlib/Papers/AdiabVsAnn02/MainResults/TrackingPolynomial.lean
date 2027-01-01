/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricGap
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainPositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A comparison potential for the fixed q = 3 example

A rational comparison of kinetic and problem energies on the
left of the cut will separate the cost expectations of two
near-minimizers. Squaring reduces the comparison to a polynomial
of degree six. Its Bernstein terms are nonnegative separately on
[0,1/10] and [1/10,37/80].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking

open Real
variable {u r : ℝ}

private def polynomial (u : ℝ) :=
  (147/200+17/20*gSym 3 u)^2 - (26/5)^2*(u*(1-u)+1/1000000)

private theorem lower_piece (hu : 0 ≤ u) (hu' : u ≤ 1/10) : 0 ≤ polynomial u := by
  have hv := sub_nonneg.mpr hu'
  unfold polynomial gSym
  linarith only [pow_nonneg hu 6,mul_nonneg (pow_nonneg hu 5) hv,
    mul_nonneg (pow_nonneg hu 4) (pow_nonneg hv 2),
    mul_nonneg (pow_nonneg hu 3) (pow_nonneg hv 3),
    mul_nonneg (pow_nonneg hu 2) (pow_nonneg hv 4),
    mul_nonneg hu (pow_nonneg hv 5),pow_nonneg hv 6]

private theorem upper_piece (hu : 1/10 ≤ u) (hu' : u ≤ 37/80) : 0 ≤ polynomial u := by
  have hv := sub_nonneg.mpr hu'
  have hx := sub_nonneg.mpr hu
  unfold polynomial gSym
  linarith only [pow_nonneg hx 6,mul_nonneg (pow_nonneg hx 5) hv,
    mul_nonneg (pow_nonneg hx 4) (pow_nonneg hv 2),
    mul_nonneg (pow_nonneg hx 3) (pow_nonneg hv 3),
    mul_nonneg (pow_nonneg hx 2) (pow_nonneg hv 4),
    mul_nonneg hx (pow_nonneg hv 5),pow_nonneg hv 6]

/-- Supporting linear bound for the two scaled energies on the left.
The extra term r covers the one-layer correction in the spin matrix. -/
theorem left_support (hu : u ∈ Set.Icc (0:ℝ) (37/80))
    (hr : r ∈ Set.Icc (0:ℝ) (1/1000000)) :
    373/200 ≤ 13/10*(2-4*√(u*(1-u)+r)) + 17/20*gSym 3 u := by
  have hp : 0 ≤ polynomial u := (le_total u (1/10)).elim (lower_piece hu.1)
      (fun h => upper_piece h hu.2)
  have hx : u ≤ 1 := by linarith [hu.2]
  have hy : 0 ≤ u*(1-u)+r := add_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hx)) hr.1
  have hg := gSym_nonneg 3 (by norm_num) u hu.1 hx
  have hh : 26/5 * √(u*(1-u)+r) ≤ 147/200+17/20*gSym 3 u := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt hy]
    unfold polynomial at hp
    linarith only [hp,hr.2]
  linarith only [hh]

/-- On the right, the problem energy alone has a uniform lower bound. -/
theorem right_support (hu : 37/80 ≤ u) : 4/3 ≤ gSym 3 u := by
  have h : 0 ≤ 28*u-4 := by linarith
  unfold gSym
  linarith only [mul_nonneg (sq_nonneg (1-u)) h]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking
