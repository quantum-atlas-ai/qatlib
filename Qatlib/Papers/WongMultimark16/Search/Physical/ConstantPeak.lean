/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CriticalClock
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Constant success and the time needed to achieve it

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {a b c d t β ω : ℝ} {n k : ℕ}
variable {g u v p f : ℕ → ℝ}


/-- A uniform contrast floor throughout a bounded detuning range. -/
theorem contrast_floor (hc : 0 < c) (hb : 1/2 ≤ β) (hd : |scaledError β c| ≤ b) :
    2/(b^2+2) ≤ contrast β c := by
  have hβ : 0 < β := by linarith
  have ht := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at ht
  rw [contrast_eq hβ hc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg b)]

/-- The peak time for a detuned two-level search. -/
def peakTime (β c : ℝ) := Real.pi/2 / frequency β c

/-- Width of the time interval after multiplying by the resonant coupling. -/
def lowerClock (b : ℝ) := Real.pi/2 / Real.sqrt (b^2/4+2)

/-- A finite lower bound on success and two-sided control of the duration. -/
theorem peak_bounds (hc : 0 < c) (hb : 1/2 ≤ β) (hu : β ≤ 2)
    (hd : |scaledError β c| ≤ b) :
    2/(b^2+2) ≤ binaryProbability β c (peakTime β c) ∧
      lowerClock b ≤ c*peakTime β c ∧ c*peakTime β c ≤ Real.pi := by
  have hp : 0 < β := by linarith
  constructor
  · rw [peakTime,binary_peak hp hc]
    refine (contrast_floor hc hb hd).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (contrast_range hp hc).2 (sq_nonneg c)]
  let z := (scaledError β c)^2/4+β
  have hz : 0 < z := by unfold z; positivity
  have he : c*peakTime β c = Real.pi/2 / Real.sqrt z := by
    rw [peakTime,scaled_frequency _ hc,← mul_div_assoc]
    exact mul_div_mul_left _ _ hc.ne'
  rw [he]
  have ht := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at ht
  have hl : 1/2 ≤ Real.sqrt z := by
    apply Real.le_sqrt_of_sq_le
    unfold z
    nlinarith [sq_nonneg (scaledError β c)]
  constructor
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.sqrt_le_sqrt (by unfold z; linarith))
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hl Real.pi_pos.le]

/-- Throughout the big-O window there is a time of order the reciprocal
coupling giving success bounded uniformly away from zero. -/
theorem bounded_peak (hc : Tendsto u atTop (𝓝 0)) (hu : ∀ᶠ n in atTop, 0 < u n)
    (hd : ∀ᶠ n in atTop, |scaledError (g n) (u n)| ≤ b) :
    ∀ᶠ n in atTop,
      2/(b^2+2) ≤ binaryProbability (g n) (u n) (peakTime (g n) (u n)) ∧
      lowerClock b ≤ u n * peakTime (g n) (u n) ∧
      u n * peakTime (g n) (u n) ≤ Real.pi := by
  have ht := from_bounded_error hc hu hd
  filter_upwards [hu,hd,ht.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    ht.eventually_lt_const (by norm_num : (1:ℝ) < 2)] with n hn hs hl hr
  exact peak_bounds hn hl.le hr.le hs

end Qatlib.Papers.WongMultimark16.Search.Physical
