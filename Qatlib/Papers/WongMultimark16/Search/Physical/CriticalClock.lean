/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.ContrastLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact timing in the little-o regime of the complete graph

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


/-- Normalized half-gap on the complete-graph time scale. -/
theorem frequency_ratio_limit (hc : Tendsto u atTop (𝓝 0)) (hu : ∀ᶠ n in atTop, 0 < u n)
    (he : Tendsto (fun n => scaledError (g n) (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt ((scaledError (g n) (u n))^2/4 + g n)) atTop (𝓝 1) := by
  have ht := (((he.pow 2).div_const 4).add (rate_of_small hc hu he)).sqrt
  norm_num at ht
  exact ht

/-- Vanishing scaled mismatch implies full contrast. -/
theorem contrast_limit (hc : Tendsto u atTop (𝓝 0)) (hu : ∀ᶠ n in atTop, 0 < u n)
    (hg : ∀ᶠ n in atTop, 0 < g n)
    (he : Tendsto (fun n => scaledError (g n) (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => contrast (g n) (u n)) atTop (𝓝 1) := by
  have ht := (rate_of_small hc hu he).const_mul 4
  have hq := ht.div ((he.pow 2).add ht) (by norm_num)
  norm_num at hq
  exact hq.congr' ((hu.and hg).mono fun n h => (contrast_eq h.2 h.1).symm)

/-- Exact first critical time is asymptotically sufficient throughout
the little-o window, without retiming the pulse. -/
theorem tuned_clock (hc : Tendsto u atTop (𝓝 0)) (hu : ∀ᶠ n in atTop, 0 < u n)
    (hg : ∀ᶠ n in atTop, 0 < g n) (ht : ∀ᶠ n in atTop, u n * v n = Real.pi/2)
    (he : Tendsto (fun n => scaledError (g n) (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => binaryProbability (g n) (u n) (v n)) atTop (𝓝 1) := by
  have hr := (frequency_ratio_limit hc hu he).mul_const (Real.pi/2)
  rw [one_mul] at hr
  have hw : Tendsto (fun n => frequency (g n) (u n)*v n) atTop (𝓝 (Real.pi/2)) := by
    apply hr.congr'
    filter_upwards [hu,ht] with n h ht'
    rw [scaled_frequency _ h,mul_right_comm (u n),ht',mul_comm]
  have hs := ((Real.continuous_sin.tendsto _).comp hw).pow 2
  rw [Real.sin_pi_div_two,one_pow] at hs
  have hd := (hc.pow 2).add ((((hc.pow 2).const_sub 1).mul (contrast_limit hc hu hg he)).mul hs)
  norm_num at hd
  exact hd

end Qatlib.Papers.WongMultimark16.Search.Physical
