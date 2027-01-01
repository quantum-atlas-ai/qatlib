/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Contrast
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# When unit success is possible in an exact two-class search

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


/-- Bounded error on the contrast scale implies convergence of the
dimensionless rate as the marked fraction vanishes. -/
theorem from_bounded_error (hc : Tendsto u atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, 0 < u n) (he : ∀ᶠ n in atTop, |scaledError (g n) (u n)| ≤ b) :
    Tendsto g atTop (𝓝 1) := by
  have hb := hc.const_mul b
  rw [mul_zero] at hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hb
  filter_upwards [hu,he] with n hn ht
  rw [Real.norm_eq_abs,← scaled_mul _ hn,abs_mul,abs_of_pos hn]
  exact mul_le_mul_of_nonneg_right ht hn.le

/-- Constant success, even with individually chosen observation times,
forces bounded normalized detuning. -/
theorem success_controls (hc : Tendsto u atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ 1) (hg : ∀ᶠ n in atTop, 0 < g n)
    (ha : 0 < a) (hs : ∀ᶠ n in atTop, a ≤ binaryProbability (g n) (u n) (v n)) :
    ∀ᶠ n in atTop, |scaledError (g n) (u n)| ≤ max 1 (8/(a/2)) := by
  have hl := hc.pow 2
  norm_num at hl
  filter_upwards [hu,hg,hs,hl.eventually_lt_const (half_pos ha)] with n h hn ht hq
  apply contrast_controls hn h.1 h.2 (half_pos ha)
  linarith only [ht,hq,(binary_ceiling hn h.1 h.2 (v n)).2]

/-- A probability tending to one forces contrast tending to one. -/
theorem unit_contrast (hc : Tendsto u atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ 1) (hg : ∀ᶠ n in atTop, 0 < g n)
    (hs : Tendsto (fun n => binaryProbability (g n) (u n) (v n)) atTop (𝓝 1)) :
    Tendsto (fun n => contrast (g n) (u n)) atTop (𝓝 1) := by
  have he := hs.sub (hc.pow 2)
  norm_num at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
  · filter_upwards [hu,hg] with n h hn
    linarith only [(binary_ceiling hn h.1 h.2 (v n)).2]
  filter_upwards [hu,hg] with n h hn
  exact (contrast_range hn h.1).2

/-- Necessity of the little-o condition for every sequence of times. -/
theorem unit_requires (hc : Tendsto u atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ 1) (hg : ∀ᶠ n in atTop, 0 < g n)
    (hs : Tendsto (fun n => binaryProbability (g n) (u n) (v n)) atTop (𝓝 1)) :
    Tendsto (fun n => scaledError (g n) (u n)) atTop (𝓝 0) := by
  have hp := success_controls hc hu hg (show (0:ℝ) < 1/2 by norm_num)
    (hs.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1) |>.mono (fun n h => h.le))
  have hl := from_bounded_error hc (hu.mono (fun _ h => h.1)) hp
  have ht := unit_contrast hc hu hg hs
  have hv := (((hl.const_mul 4).mul (ht.const_sub 1)).div ht one_ne_zero).sqrt
  norm_num at hv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply hv.congr'
  filter_upwards [hu,hg] with n h hn
  rw [sub_zero,Real.norm_eq_abs,← contrast_loss hn h.1,
    mul_div_cancel_right₀ _ (contrast_range hn h.1).1.ne',Real.sqrt_sq_eq_abs]

/-- The vanishing-error regime includes the exact resonance. -/
theorem rate_of_small (hc : Tendsto u atTop (𝓝 0)) (hu : ∀ᶠ n in atTop, 0 < u n)
    (he : Tendsto (fun n => scaledError (g n) (u n)) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 1) := by
  have ht := (he.mul hc).add_const 1
  rw [zero_mul,zero_add] at ht
  exact ht.congr' (hu.mono (fun n h => by rw [scaled_mul _ h,sub_add_cancel]))

end Qatlib.Papers.WongMultimark16.Search.Physical
