/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LineTail
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.BoxSignal
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WeakMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Bounding the spectral depth by the width of a one-dimensional momentum box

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

variable {γ δ : ℝ} {r : ℕ}

/-- For a sufficiently wide box the contribution outside it is bounded
by twice the width after multiplying the secular equation by the depth. -/
theorem line_outer (hg : 0 < γ) (hd : 0 < δ) (hr : r < n)
    (hu : (n : ℝ)^2 * δ ≤ γ * (r : ℝ)^2) :
    ∑ m ∈ farModes n 1 r, δ * (γ * energy m + δ)⁻¹ ≤ 2 * (r : ℝ) := by
  have h : ∀ m ∈ farModes n 1 r,
      δ * (γ * energy m + δ)⁻¹ ≤ (δ/γ) * (energy m)⁻¹ := by
    intro m hm
    have he := rest_pos (mem_filter.mp hm).1
    rw [← div_eq_mul_inv,← div_eq_mul_inv]
    field_simp
    nlinarith
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (line_reciprocal hr) (by positivity)).trans ?_
  field_simp
  nlinarith [mul_nonneg hg.le (Nat.cast_nonneg r : (0:ℝ) ≤ r)]

/-- A solution to the secular equation has dimensionless depth at most
six times the integer width, including weak and sub-grid couplings. -/
theorem line_depth (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n 1 (-δ) = 1)
    (hr : 1 ≤ r) (hrn : r ≤ n)
    (hu : (n : ℝ)^2 * δ ≤ max γ 1 * (r : ℝ)^2) :
    (n : ℝ) * δ ≤ 6 * (r : ℝ) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hl : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hd' := depth_le_one hg hd hf
  rcases eq_or_lt_of_le hrn with h | h
  · subst r
    nlinarith
  rcases le_total γ 1 with hw | hw
  · rw [max_eq_right hw, one_mul] at hu
    apply le_of_mul_le_mul_left _ hn
    nlinarith
  rw [max_eq_left hw] at hu
  let f := fun m : V n 1 => δ * (γ * energy m + δ)⁻¹
  have hs : ∑ m, f m = (n : ℝ) * δ := by
    rw [secular,pow_one,← div_eq_inv_mul,div_eq_iff hn.ne',one_mul] at hf
    simp only [sub_neg_eq_add] at hf
    unfold f
    rw [← mul_sum,mul_comm]
    exact congrArg (fun x => x * δ) hf
  have hz : f 0 = 1 := by simp [f,hd.ne']
  have hc : ∑ m ∈ core n 1 r, f m ≤ 3 * (r:ℝ) := by
    have hm : ∀ m ∈ core n 1 r, f m ≤ 1 := by
      intro m _
      have hp := mul_nonneg hg.le (energy_nonneg m)
      unfold f
      rw [← div_eq_mul_inv,div_le_iff₀ (by linarith)]
      linarith
    refine (sum_le_sum hm).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    simpa only [core,pow_one] using count_box (rest n 1) hr
  rw [← add_sum_erase _ _ (mem_univ 0),hz,
    ← sum_filter_add_sum_filter_not _ (fun m => maxNorm n m ≤ r)] at hs
  have he : 1 + ((∑ m ∈ core n 1 r, f m) + ∑ m ∈ farModes n 1 r, f m) =
      (n : ℝ) * δ := hs
  have ha : ∑ m ∈ farModes n 1 r, f m ≤ 2 * (r : ℝ) := line_outer hg hd h hu
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
