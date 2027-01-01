/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Bracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Finite exponential bounds for the stationarity tests

The entire calculation is reduced to rational tests on a short Taylor
polynomial at half the argument. The analytic remainder is bounded
uniformly on the interval [−1,1].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Shape

/-- Fourteen terms of the real exponential at half the argument. -/
def series (t : ℝ) := ∑ j ∈ Finset.range 14, (t/2)^j / (j.factorial:ℝ)

/-- Fixed outward tolerance for the Taylor polynomial. -/
def slack : ℝ := 1 / 10000000000

/-- The two rational tests use the same uniform remainder. -/
theorem series_bound {t : ℝ} (ht : |t/2| ≤ 1) :
    series t - slack ≤ Real.exp (t/2) ∧ Real.exp (t/2) ≤ series t + slack := by
  have h := Real.exp_bound ht (by decide : 0 < 14)
  have he : |Real.exp (t/2) - series t| ≤ slack := by
    refine h.trans ?_
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) ht)).trans ?_
    norm_num [slack,Nat.factorial]
  exact ⟨by linarith only [(abs_le.mp he).1],by linarith only [(abs_le.mp he).2]⟩

/-- Verify the lower endpoint sign by an upper estimate of the exponential. -/
theorem sign_left {F : Shape} {z : ℝ} (ht : |F.T z / 2| ≤ 1)
    (hm : 0 ≤ z * (F.q - F.u z))
    (he : z * (F.q - F.u z) * (series (F.T z) + slack)^2 ≤ F.u z) :
    F.equation z ≤ 0 := by
  apply sub_nonpos.mpr
  have hx : Real.exp (F.T z) = Real.exp (F.T z/2)^2 := by
    rw [sq,← Real.exp_add,add_halves]
  rw [hx]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le (series_bound ht).2 2) hm).trans he

/-- Verify the upper endpoint sign by a lower estimate of the exponential. -/
theorem sign_right {F : Shape} {z : ℝ} (ht : |F.T z / 2| ≤ 1)
    (hm : 0 ≤ z * (F.q - F.u z)) (hp : 0 ≤ series (F.T z) - slack)
    (he : F.u z ≤ z * (F.q - F.u z) * (series (F.T z) - slack)^2) :
    0 ≤ F.equation z := by
  apply sub_nonneg.mpr
  have hx : Real.exp (F.T z) = Real.exp (F.T z/2)^2 := by
    rw [sq,← Real.exp_add,add_halves]
  rw [hx]
  exact he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (series_bound ht).1 2) hm)

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
