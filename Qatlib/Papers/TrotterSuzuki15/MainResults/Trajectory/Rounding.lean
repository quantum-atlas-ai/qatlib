/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A uniform ratio and the exact implication from Eq. (14) to Eq. (4)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open SourceTermCount

/-- Any positive integer above the pre-ceiling expression makes
the ratio, multiplied by the balancing factor, at most 12/25. -/
theorem scaled_ratio (k : ℕ) {L r : ℕ} {B y t ε : ℝ}
    (hL : 0 < L) (hy : 0 ≤ y) (ht : 0 < t) (hε : 0 < ε)
    (hr : 0 < r) (h : sourceSegmentReal (k+1) L B y t ε ≤ r) :
    ratio (2*L*5^k) (t/r) B * balance (k+1) L y t ε ≤ 12/25 := by
  have hr' : (0:ℝ) < r := by positivity
  apply (mul_le_mul_iff_left₀ hr').mp
  calc
    _ = 12/25 * sourceSegmentReal (k+1) L B y t ε := by
      rw [segment_factor (k+1) (by positivity) hy ht hε,ratio]
      push_cast
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

/-- The exact ceiling in Eq. (14) makes the common ratio at most
12/125. The estimate remains valid after increasing the count. -/
theorem ratio_bound (k : ℕ) {L r : ℕ} {B y t ε : ℝ}
    (hL : 0 < L) (hB : 0 ≤ B) (hy : 0 ≤ y) (ht : 0 < t) (hε : 0 < ε) (hyt : ε ≤ y*t)
    (hr : 0 < r) (h : sourceSegmentReal (k+1) L B y t ε ≤ r) :
    ratio (2*L*5^k) (t/r) B ≤ 12/125 := by
  have h0 : 0 ≤ ratio (2*L*5^k) (t/r) B := by unfold ratio; positivity
  have ha := balance_lower (k+1) (L := L) (by exact_mod_cast hL) hε hyt
  have hi := (mul_le_mul_of_nonneg_left ha h0).trans (scaled_ratio k hL hy ht hε hr h)
  linarith

/-- The unrounded balance absorbs both factors of the macro length
and the state-time height. -/
theorem absorb_macro (k L : ℕ) {ρ y t ε : ℝ}
    (hρ : 0 ≤ ρ) (hy : 0 ≤ y) (ht : 0 ≤ t) (hε : 0 < ε)
    (h : ρ * balance (k+1) L y t ε ≤ 1) :
    4*((2*L*5^k:ℕ):ℝ)^2 * ρ^(2*(k+1)) * (y*t) ≤ ε := by
  have ha : 0 ≤ balance (k+1) L y t ε := by unfold balance; positivity
  have hs := pow_le_one₀ (mul_nonneg hρ ha) h (n := 2*(k+1))
  calc
    _ = (16:ℝ)/25 * (ρ * balance (k+1) L y t ε)^(2*(k+1)) * ε := by
      rw [mul_pow ρ,balance_power (by omega) (by positivity) hy ht hε]
      push_cast
      field_simp
      ring
    _ ≤ 16/25 * 1 * ε := by gcongr
    _ ≤ ε := by linarith

/-- Any sufficiently large positive integer satisfies the source
criterion when the nested bounds are controlled by B^j y. This is
the implication from Eq. (14) back to Eq. (4). -/
theorem geometric_criterion (k : ℕ) {L r : ℕ} {B y t ε : ℝ}
    (hL : 0 < L) (hB : 0 ≤ B) (hy : 0 ≤ y) (ht : 0 < t) (hε : 0 < ε) (hyt : ε ≤ y*t)
    (hr : 0 < r) (h : sourceSegmentReal (k+1) L B y t ε ≤ r)
    {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hc : ∀ j, b j ≤ B^j*y) :
    budget (2*(k+1)) (2*L*5^k) r t b ≤ ε := by
  have h1 := ratio_bound k hL hB hy ht hε hyt hr h
  have h2 := scaled_ratio k hL hy ht hε hr h
  refine (budget_geometric _ _ _ ht.le hB hy hc hb (by linarith)).trans ?_
  exact absorb_macro k L (by unfold ratio; positivity) hy ht.le hε (by linarith)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
