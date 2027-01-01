/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An exact finite correction that reverses a small negative derivative

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- If the continuum derivative is only weakly negative near the
higher well, one mesh correction can favor motion to the left. -/
theorem shifted_left (ha : 0 < a) (hn : 0 < n) (hi : 0 < i) (hx : 1/2 < fraction n i)
    (hu : fraction n i < 1)
    (hs : 0 < slope a (fraction n i)+4*(1-fraction n i)/n) :
    rightProb a n i < leftProb a n i := by
  let x := fraction n i
  have hp : 0 < x := by dsimp [x];linarith
  have hv : 0 < 1-x := sub_pos.mpr hu
  have hl : log (1-x)-log x < rise a n (i-1) := by
    rw [fall_eq ha hn hi,lt_div_iff₀ ha]
    dsimp only [x]
    unfold gradient
    unfold slope at hs
    linarith only [hs]
  have he : 1-x < x*exp (rise a n (i-1)) := by
    rw [← log_lt_log_iff hv (mul_pos hp (exp_pos _)),log_mul hp.ne' (exp_pos _).ne',log_exp]
    linarith
  have he' : 1-x < x*min 1 (exp (rise a n (i-1))) := by
    rw [mul_min_of_nonneg _ _ hp.le,mul_one]
    exact lt_min (by dsimp [x];linarith) he
  exact lt_of_le_of_lt (mul_le_of_le_one_right hv.le (min_le_left _ _)) he'

/-- Near the high-weight minimum, the cubic part of the derivative
decreases, making the logarithmic increments alone sufficient. -/
theorem gradient_near (hxy : x ≤ y) (hy : y ≤ 0.68) :
    gradient y ≤ gradient x := by
  have hv : 28*(x+y) ≤ 40 := by linarith
  unfold gradient
  linarith only [mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hxy)]

/-- One-sided drop in the log odds, with denominators bounded away
from the singular endpoints. -/
theorem odds_drop (hx : 1/2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.68) :
    (log y-log (1-y))-(log x-log (1-x)) ≤ 6*(y-x) := by
  have hp : 0 < x := by linarith
  have hq : 0 < y := hp.trans_le hxy
  have hl : 0 < 1-y := by linarith
  have hu : 0 < 1-x := by linarith
  have h₁ := log_le_sub_one_of_pos (div_pos hq hp)
  have h₂ := log_le_sub_one_of_pos (div_pos hu hl)
  rw [log_div hq.ne' hp.ne'] at h₁
  rw [log_div hu.ne' hl.ne'] at h₂
  have h₃ : y/x ≤ 1+2*(y-x) := by
    rw [div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hxy)]
  have h₄ : (1-x)/(1-y) ≤ 1+4*(y-x) := by
    rw [div_le_iff₀ hl]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 1/4 ≤ 1-y by linarith) (sub_nonneg.mpr hxy)]
  linarith only [h₁,h₂,h₃,h₄]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
