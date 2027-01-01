/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LeadingScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Quantitative limits for the two energies and derivatives

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ ε x J : ℝ}

/-- Transfer the relative energy estimate to the leading walk scale. -/
theorem Fine.energy_prediction (a : Fine n d γ ε) (hn : 1 < n) (hd : 0 < d)
    (hj : 0 < J) (he : |J - latSum2 n d| ≤ ε * latSum2 n d)
    (hx : |x| * width n d ≤ 4) (hz : x ≠ 0) (hf : secular γ n d (γ*x) = 1) :
    |(|x| * Real.sqrt ((n:ℝ)^d * J)) - 1| ≤ 73 * ε := by
  let q := Real.sqrt J / Real.sqrt (latSum2 n d)
  have hs := latSum2_pos hn hd
  have hq : 0 < q := div_pos (Real.sqrt_pos.mpr hj) (Real.sqrt_pos.mpr hs)
  have hr : |q-1| ≤ ε := root_ratio hs hj he
  have hu : q ≤ 2 := by linarith [a.half,(abs_le.mp hr).2]
  have h := mul_le_mul hu (a.root_error hx hz hf) (abs_nonneg _) (by norm_num)
  rw [← abs_of_pos hq,← abs_mul] at h
  have hw : q * width n d = Real.sqrt ((n:ℝ)^d * J) := by
    have hp := Real.sqrt_pos.mpr hs
    rw [width,Real.sqrt_mul (volume_pos n d).le,Real.sqrt_mul (volume_pos n d).le]
    unfold q
    field_simp
  rw [← hw]
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨h₃,h₄⟩ := abs_le.mp hr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Conversion from a scaled overlap estimate to a derivative estimate. -/
theorem derivative_ratio {p u : ℝ} (he : 146*ε ≤ 1)
    (hu : |u-1| ≤ 73*ε) (hs : |u^2*p-2| ≤ 132*ε) :
    |p-2| ≤ 2280*ε := by
  obtain ⟨ha,hb⟩ := abs_le.mp hu
  have h1 : 1/2 ≤ u := by linarith
  have h2 : u ≤ 3/2 := by linarith
  have hp : 0 ≤ ε := by linarith [abs_nonneg (u-1)]
  have h3 : |u^2-1| ≤ 219*ε := by
    rw [show (1:ℝ) = 1^2 by norm_num,sq_sub_sq,abs_mul,abs_of_pos (by linarith : 0 < u+1)]
    exact (mul_le_mul (by linarith : u+1 ≤ 3) hu (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h4 : |u^2*(p-2)| ≤ 570*ε := by
    obtain ⟨hc,hd⟩ := abs_le.mp h3
    obtain ⟨he,hf⟩ := abs_le.mp hs
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,abs_of_nonneg (sq_nonneg u)] at h4
  have h5 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h1 2) (abs_nonneg (p-2))
  linarith

/-- For either central root, γ² F′(E)/J is within 2280ε of two,
where J is an admissible leading second moment. -/
theorem Fine.derivative_prediction (a : Fine n d γ ε) (hn : 1 < n) (hd : 0 < d)
    (hj : 0 < J) (he : |J - latSum2 n d| ≤ ε * latSum2 n d) (hh : 146*ε ≤ 1)
    (hx : |x| * width n d ≤ 4) (hz : x ≠ 0) (hf : secular γ n d (γ*x) = 1) :
    |γ^2 * deriv (secular γ n d) (γ*x) / J - 2| ≤ 2280 * ε := by
  rw [(slope_derivative (a.no_pole hx hz)).deriv]
  refine derivative_ratio hh (a.energy_prediction hn hd hj he hx hz hf) ?_
  rw [mul_pow,sq_abs,Real.sq_sqrt (by positivity)]
  have h := a.scaled_slope hx hz hf
  convert h using 2
  field_simp

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
