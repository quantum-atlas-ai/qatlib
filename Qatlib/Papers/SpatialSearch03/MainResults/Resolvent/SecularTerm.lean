/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LowLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The summand of the low-dimensional secular limit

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

/-- For negative rescaled energy x, put u = 1/m² in the limiting equation
and u = 4π²/(n² E(k)) on the discrete lattice. -/
def shiftTerm (x u : ℝ) := x * u^2 / (1 - x*u)

theorem shiftTerm_zero (x : ℝ) : shiftTerm x 0 = 0 := by simp [shiftTerm]

theorem shiftTerm_formula (x q : ℝ) :
    shiftTerm x q⁻¹ = x / (q * (q-x)) := by
  by_cases hq : q = 0
  · simp [hq,shiftTerm_zero]
  have he : 1 - x*q⁻¹ = (q-x)/q := by field_simp
  rw [shiftTerm,he,div_div_eq_mul_div]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv,inv_pow]
  field_simp

variable {x y u : ℝ}

theorem shift_denominator (hx : x ≤ 0) (hu : 0 ≤ u) :
    1 ≤ 1 - x*u := by linarith [mul_nonpos_of_nonpos_of_nonneg hx hu]

theorem shiftTerm_bounds (hx : x ≤ 0) (hu : 0 ≤ u) :
    x * u^2 ≤ shiftTerm x u ∧ shiftTerm x u ≤ 0 := by
  have hh := shift_denominator hx hu
  have hp := zero_lt_one.trans_le hh
  have hl := mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg u)
  refine ⟨(le_div_iff₀ hp).mpr ?_,div_nonpos_of_nonpos_of_nonneg hl hp.le⟩
  simpa using mul_le_mul_of_nonpos_left hh hl

theorem shiftTerm_norm (hx : x ≤ 0) (hu : 0 ≤ u) :
    ‖shiftTerm x u‖ ≤ (-x) * u^2 := by
  have h := shiftTerm_bounds hx hu
  rw [Real.norm_eq_abs,abs_of_nonpos h.2,neg_mul]
  exact neg_le_neg h.1

theorem shiftTerm_mono (hxy : x ≤ y) (hy : y ≤ 0) (hu : 0 ≤ u) :
    shiftTerm x u ≤ shiftTerm y u := by
  rw [shiftTerm,shiftTerm,div_le_div_iff₀
    (zero_lt_one.trans_le (shift_denominator (hxy.trans hy) hu))
    (zero_lt_one.trans_le (shift_denominator hy hu))]
  linarith [mul_le_mul_of_nonneg_right hxy (sq_nonneg u)]

theorem shiftTerm_continuous (hx : x ≤ 0) (hu : 0 ≤ u) :
    ContinuousAt (fun p : ℝ × ℝ => shiftTerm p.1 p.2) (x,u) := by
  have h : (1:ℝ) - x*u ≠ 0 := (zero_lt_one.trans_le (shift_denominator hx hu)).ne'
  unfold shiftTerm
  fun_prop (disch:=assumption)

theorem frequencySq_nonneg (m : Frequency d) : 0 ≤ frequencySq m :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem shiftTerm_summable (hd : d ≤ 3) (hx : x ≤ 0) :
    Summable (fun m : Frequency d => shiftTerm x (frequencySq m)⁻¹) := by
  refine Summable.of_norm_bounded ((inverseFourth_summable hd).mul_left (-x)) ?_
  exact fun m => shiftTerm_norm hx (inv_nonneg.mpr (frequencySq_nonneg m))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
