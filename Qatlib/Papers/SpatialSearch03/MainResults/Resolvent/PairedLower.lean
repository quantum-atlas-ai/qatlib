/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.HalfMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A lower bound on the mean reciprocal change by completing squares

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}


theorem reciprocal_trial {u : ℝ} (hu : 0 < u) (q w : ℝ) :
    2*q*w - w^2*u ≤ q^2 * u⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ hu]
  linarith [sq_nonneg (q - w*u)]

/-- Opposite trial weights remove the odd part of the shift. Replacing c by
its maximum only in the quadratic error leaves an explicit lower bound. -/
theorem reciprocal_shift_lower {q c z : ℝ} (hq : 0 < q) (hc : c ≤ 3/4)
    (hp : 0 < q+c+z) (hm : 0 < q+c-z) :
    -c + z^2 / (q+3/4) ≤ q^2 * (((q+c+z)⁻¹ + (q+c-z)⁻¹)/2 - q⁻¹) := by
  let t := z / (q+3/4)
  have ha := reciprocal_trial hp q (1-t)
  have hb := reciprocal_trial hm q (1+t)
  have h1 : 0 ≤ t^2 * (3/4-c) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hc)
  have h2 : z^2 / (q+3/4) = t*z := by unfold t;ring
  have h3 : t^2*(q+3/4) = t*z := by unfold t;field_simp
  have h4 : q^2*q⁻¹ = q := by field_simp
  rw [h2]
  linarith

theorem pairedLimit_lower {m : Frequency 3} (hm : m ≠ 0) (p : HalfPair 3) :
    -stepCost p + stepLinear m p ^ 2 / (frequencySq m + 3/4) ≤
      frequencySq m ^ 2 * pairedLimit m p := by
  have hp : 0 < frequencySq m := zero_lt_one.trans_le (frequencySq_one hm)
  have hh (t : HalfPair 3) : 0 < frequencySq (fineIndex m t) / 4 :=
    div_pos (zero_lt_one.trans_le (frequencySq_one (fineIndex_nonzero hm t))) (by norm_num)
  have h1 := hh p
  have h2 := hh p.swap
  rw [fineIndex_sq] at h1
  rw [fineIndex_swap_sq] at h2
  have he := reciprocal_shift_lower hp (stepCost_upper p) h1 h2
  rw [← fineIndex_sq,← fineIndex_swap_sq] at he
  rw [inv_div,inv_div] at he
  simpa only [pairedLimit,div_eq_mul_inv] using he

/-- Unnormalized sum over the 64 half-grid displacements. -/
def cubicLayer (m : Frequency 3) := ∑ p : HalfPair 3, pairedLimit m p

theorem cubicLayer_lower {m : Frequency 3} (hm : m ≠ 0) :
    -24 + 32 * frequencySq m / (frequencySq m + 3/4) ≤
      frequencySq m ^ 2 * cubicLayer m := by
  have h := sum_le_sum (s:=univ) fun p _ => pairedLimit_lower hm p
  rw [sum_add_distrib,sum_neg_distrib,stepCost_sum,← sum_div,stepLinear_sum_sq,← mul_sum] at h
  exact h

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
