/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Geometric
public import Qatlib.Papers.TrotterSuzuki15.MainResults.SourceTermCount.TermCountBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Factoring the source segment count without rounding the powers
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open SourceTermCount

/-- The two fractional-power factors in the prescribed segment
count, with one factor of five retained to balance the block length. -/
def balance (p : ℕ) (L y t ε : ℝ) :=
  5 * L^(1/(p:ℝ)) * (y*t/ε)^(1/(2*(p:ℝ)))

/-- The source assumptions give a uniform lower bound on the
balancing factor independently of the structure constants. -/
theorem balance_lower (p : ℕ) {L y t ε : ℝ} (hL : 1 ≤ L)
    (hε : 0 < ε) (hyt : ε ≤ y*t) : 5 ≤ balance p L y t ε := by
  have h1 := Real.one_le_rpow hL (by positivity : (0 : ℝ) ≤ 1/(p:ℝ))
  have h2 := Real.one_le_rpow ((one_le_div hε).mpr hyt)
    (by positivity : (0 : ℝ) ≤ 1/(2*(p:ℝ)))
  exact (le_mul_of_one_le_right (by norm_num) h1).trans
    (le_mul_of_one_le_right (by positivity) h2)

/-- Taking the 2p-th power cancels both roots. This identity is exact
on the whole parameter domain of Eq. (14). -/
theorem balance_power {p : ℕ} (hp : 0 < p) {L y t ε : ℝ}
    (hL : 0 ≤ L) (hy : 0 ≤ y) (ht : 0 ≤ t) (hε : 0 < ε) :
    (balance p L y t ε)^(2*p) = (5:ℝ)^(2*p) * L^2 * (y*t/ε) := by
  have h1 : (L ^ (1/(p:ℝ))) ^ p = L := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hL hp.ne'
  have h2 : ((y*t/ε)^(1/(2*(p:ℝ)))) ^ (2*p) = y*t/ε := by
    rw [one_div,show 2*(p:ℝ) = ((2*p:ℕ):ℝ) by push_cast; rfl]
    exact Real.rpow_inv_natCast_pow (by positivity) (by positivity)
  have h3 : (L ^ (1/(p:ℝ))) ^ (2*p) = L^2 := by rw [Nat.mul_comm,pow_mul,h1]
  rw [balance,mul_pow,mul_pow,h2,h3]

/-- Factor the precise pre-ceiling expression of Eq. (14),
including its constants and the physical duration. -/
theorem segment_factor (p : ℕ) {L B y t ε : ℝ}
    (hL : 0 < L) (hy : 0 ≤ y) (ht : 0 < t) (hε : 0 < ε) :
    sourceSegmentReal p L B y t ε = (5:ℝ)^(p+1) * L * B * t * balance p L y t ε := by
  unfold sourceSegmentReal balance
  rw [Real.rpow_add hL,Real.rpow_one,Real.rpow_add ht,Real.rpow_one,
    Real.div_rpow (by positivity) hε.le,Real.mul_rpow hy ht.le,pow_succ (5:ℝ) (p+1)]
  ring

/-- Positive structure norm and the stated accuracy regime give a
positive integer count even when the real expression is below one. -/
theorem segments_pos (p : ℕ) {L B y t ε : ℝ}
    (hL : 1 ≤ L) (hB : 0 < B) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hε : 0 < ε) (hyt : ε ≤ y*t) :
    0 < sourceSegments p L B y t ε := by
  have hL' : 0 < L := by linarith
  have ht' : 0 < t := by
    rcases ht.eq_or_lt with he|he
    · rw [← he,mul_zero] at hyt
      linarith
    exact he
  have ha : 0 < balance p L y t ε := lt_of_lt_of_le (by norm_num) (balance_lower p hL hε hyt)
  apply Nat.ceil_pos.mpr
  rw [segment_factor p hL' hy ht' hε]
  positivity

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
