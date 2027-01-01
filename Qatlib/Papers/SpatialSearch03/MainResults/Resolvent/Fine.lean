/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.BothSigns
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Leakage
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Simple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A quantitative two-pole regime for both signs of the displacement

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


variable {γ x ε : ℝ}

/-- Detuning and distance from the nonzero Fourier poles, both measured
in units of the inverse walk time. -/
structure Fine (n d : ℕ) [NeZero n] (γ ε : ℝ) : Prop where
  rate : 0 < γ
  small : 0 ≤ ε
  half : ε ≤ 1/2
  scale : 0 < width n d
  aligned : |(n : ℝ)^d * (γ - latSum1 n d)| ≤ ε * width n d
  clear : ∀ m ∈ rest n d, 4 ≤ ε * (energy m * width n d)

/-- The fine estimates imply the coarse root and success bounds. -/
theorem Fine.tuned (a : Fine n d γ ε) : Tuned n d γ 1 := by
  refine ⟨a.rate, zero_le_one, a.scale,
    a.aligned.trans (mul_le_mul_of_nonneg_right (by linarith [a.half]) a.scale.le), ?_⟩
  intro m hm
  linarith [a.clear m hm,mul_le_mul_of_nonneg_right a.half
    (mul_nonneg (rest_pos hm).le a.scale.le)]

/-- The absolute displacement is a uniformly small fraction of every nonzero energy. -/
theorem Fine.relative (a : Fine n d γ ε) (hx : |x| * width n d ≤ 4)
    (m : V n d) (hm : m ∈ rest n d) : |x| ≤ ε * energy m := by
  apply le_of_mul_le_mul_right _ a.scale
  rw [mul_assoc ε]
  exact hx.trans (a.clear m hm)

/-- On this interval the secular condition implies the equation with
the zero pole removed. -/
theorem secular_crossing (hg : 0 < γ) (hx : x ≠ 0)
    (hf : secular γ n d (γ * x) = 1) : crossing n d γ x = 1 := by
  have hv := volume_pos n d
  have hs : ∑ m : V n d, (energy m - x)⁻¹ = (n:ℝ)^d * γ := by
    rw [secular,← div_eq_inv_mul,div_eq_iff hv.ne',one_mul] at hf
    have he : ∀ m : V n d, (γ * dispersion (waveVector n m) - γ * x)⁻¹ =
        γ⁻¹ * (energy m - x)⁻¹ := by
      intro m
      rw [← mul_sub,mul_inv]
      rfl
    simp_rw [he,← mul_sum] at hf
    rw [← div_eq_inv_mul,div_eq_iff hg.ne'] at hf
    exact hf
  rw [← add_sum_erase _ _ (mem_univ 0),energy_zero,zero_sub,inv_neg] at hs
  unfold crossing rest
  rw [← hs]
  field_simp
  ring

/-- The first power of the shifted reciprocal has relative error at most 2ε. -/
theorem ratio_control {e : ℝ} (he : 0 < e) (hh : ε ≤ 1/2)
    (hx : |x| ≤ ε*e) : 0 < e/(e-x) ∧ |e/(e-x) - 1| ≤ 2*ε := by
  have hu : 0 < e-x := by linarith [mul_le_mul_of_nonneg_right hh he.le,le_abs_self x]
  have hn : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg x).trans hx) he
  refine ⟨div_pos he hu,?_⟩
  rw [div_sub_one hu.ne',sub_sub_cancel,abs_div,abs_of_pos hu,div_le_iff₀ hu]
  have hl : e ≤ 2*(e-x) := by linarith [mul_le_mul_of_nonneg_right hh he.le,le_abs_self x]
  exact hx.trans (by linarith [mul_le_mul_of_nonneg_left hl hn])

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
