/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SecularLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Monotonicity and behavior at the zero pole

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

theorem shift_sum_mono (hd : d ≤ 3) {x y : ℝ} (h : x ≤ y) (hy : y < 0) :
    ∑' m : Frequency d, shiftTerm x (frequencySq m)⁻¹ ≤
      ∑' m : Frequency d, shiftTerm y (frequencySq m)⁻¹ :=
  (shiftTerm_summable hd (h.trans hy.le)).tsum_le_tsum
    (fun m => shiftTerm_mono h hy.le (inv_nonneg.mpr (frequencySq_nonneg m)))
    (shiftTerm_summable hd hy.le)

/-- Even when a mode contributes zero, the explicit pole makes the
secular response strictly increasing on the negative half-line. -/
theorem limitResponse_strict (hd : d ≤ 3) :
    StrictMonoOn (limitResponse d) (Set.Iio 0) := by
  intro x hx y hy h
  have ht := shift_sum_mono hd h.le hy
  have hr := one_div_lt_one_div_of_neg_of_lt (show y < 0 from hy) h
  unfold limitResponse modeResponse
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- For each a the limiting equation has a negative upper bracket. -/
theorem limitResponse_above (hd : d ≤ 3) (a : ℝ) :
    ∃ x : ℝ, x < 0 ∧ a < limitResponse d x := by
  let u := ∑' m : Frequency d, shiftTerm (-1) (frequencySq m)⁻¹
  let b := max 1 (a * (4*π^2) - u + 1)
  have hb : 1 ≤ b := le_max_left _ _
  have hp := zero_lt_one.trans_le hb
  have hx : -(1:ℝ) / b < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hp
  have hl : -1 ≤ -(1:ℝ) / b := (le_div_iff₀ hp).mpr (by linarith)
  refine ⟨_,hx,?_⟩
  rw [limitResponse,modeResponse,lt_div_iff₀ (by positivity),
    show (1:ℝ) / (-1/b) = -b by field_simp]
  have h := shift_sum_mono hd hl hx
  have hu : a * (4*π^2) - u + 1 ≤ b := le_max_right _ _
  unfold u at hu
  linarith

/-- All terms of the series are nonpositive. Truncation therefore gives
an upper bound, with no cancellation in the omitted tail. -/
theorem shift_sum_upper (hd : d ≤ 3) {x : ℝ} (hx : x < 0) (s : Finset (Frequency d)) :
    ∑' m : Frequency d, shiftTerm x (frequencySq m)⁻¹ ≤
      ∑ m ∈ s, shiftTerm x (frequencySq m)⁻¹ := by
  have h := (shiftTerm_summable hd hx.le).neg.sum_le_tsum s (fun m _ =>
    neg_nonneg.mpr (shiftTerm_bounds hx.le (inv_nonneg.mpr (frequencySq_nonneg m))).2)
  rw [sum_neg_distrib,tsum_neg] at h
  exact neg_le_neg_iff.mp h

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
