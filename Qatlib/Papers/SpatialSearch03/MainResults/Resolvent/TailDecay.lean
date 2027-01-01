/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WindingScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform error bounds for the exponentially small row corrections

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

open Real

def windingFactor (x : ℝ) := (exp (2*x)-1)⁻¹

variable {a b t u w D : ℝ}

theorem exp_twice_lower (ht : 1 ≤ t) : 2 ≤ exp (2*t) := by
  linarith [add_one_le_exp (2*t)]

theorem windingFactor_pos (ht : 1 ≤ t) : 0 < windingFactor t :=
  inv_pos.mpr (by linarith [exp_twice_lower ht])

theorem windingFactor_bound (hb : 1 ≤ b) (ht : b ≤ t) :
    windingFactor t ≤ 120 / b^5 := by
  have h1 : 2 ≤ exp t := by linarith [add_one_le_exp t]
  have h2 : exp t ≤ exp (2*t)-1 := by
    rw [two_mul,exp_add]
    nlinarith
  have h : b^5 / 120 ≤ exp b := by
    simpa [Nat.factorial] using pow_div_factorial_le_exp b (by linarith) 5
  have hp := zero_lt_one.trans_le hb
  rw [windingFactor,← inv_div]
  exact inv_anti₀ (by positivity) (h.trans ((exp_le_exp.mpr ht).trans h2))

/-- A relative error estimate for the exponentially decaying part. -/
theorem windingFactor_change (ht : 1 ≤ t) (ha : t ≤ a) :
    0 ≤ windingFactor t - windingFactor a ∧
    windingFactor t - windingFactor a ≤ 4*(a-t)*windingFactor t := by
  have hp := exp_twice_lower ht
  have hu := exp_twice_lower (ht.trans ha)
  have ht' : 0 < exp (2*t)-1 := by linarith
  have ha' : 0 < exp (2*a)-1 := by linarith
  have h1 : 0 ≤ a-t := sub_nonneg.mpr ha
  have h := add_one_le_exp (2*t-2*a)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h
  have h2 : exp (2*a) - exp (2*t) ≤ 4*(a-t)*(exp (2*a)-1) := by
    linarith [mul_le_mul_of_nonneg_left hu h1]
  unfold windingFactor
  have hm := exp_le_exp.mpr (by linarith : 2*t ≤ 2*a)
  refine ⟨sub_nonneg.mpr (inv_anti₀ ht' (by linarith)),?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ ht',sub_mul,inv_mul_cancel₀ ht'.ne',
    ← div_eq_inv_mul,sub_le_comm,le_div_iff₀ ha']
  linarith

/-- The comparison only uses that the denominators are at least one.
The excess powers still leave a summable upper bound. -/
theorem windingProduct_change (ht : 1 ≤ t) (ha : t ≤ a) (hw : 1 ≤ w)
    (h1 : a-t ≤ D) (h2 : |w-a| ≤ D) :
    |w⁻¹ * windingFactor t - a⁻¹ * windingFactor a| ≤ 5*D*windingFactor t := by
  have h0 : 0 ≤ D := (abs_nonneg _).trans h2
  have hp := zero_lt_one.trans_le hw
  have hu := zero_lt_one.trans_le (ht.trans ha)
  have hv := windingFactor_pos ht
  have h3 : |w⁻¹ - a⁻¹| ≤ D := by
    rw [show w⁻¹ - a⁻¹ = (a-w)/(w*a) by field_simp,abs_div,abs_sub_comm,
      abs_of_pos (mul_pos hp hu),div_le_iff₀ (by positivity)]
    exact h2.trans (le_mul_of_one_le_right h0 (one_le_mul_of_one_le_of_one_le hw (ht.trans ha)))
  obtain ⟨h4,h5⟩ := windingFactor_change ht ha
  rw [show w⁻¹ * windingFactor t - a⁻¹ * windingFactor a =
    (w⁻¹ - a⁻¹) * windingFactor t + a⁻¹ * (windingFactor t - windingFactor a) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hv,abs_of_pos (inv_pos.mpr hu),abs_of_nonneg h4]
  have hh := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (ht.trans ha)) h4
  linarith [mul_le_mul_of_nonneg_right h3 hv.le,mul_le_mul_of_nonneg_right h1 hv.le]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
