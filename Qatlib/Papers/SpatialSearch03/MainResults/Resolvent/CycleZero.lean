/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CyclePolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The singular Fourier row has reciprocal sum (n²−1)/12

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

variable [NeZero n]

/-- The nonzero Fourier coefficients of the discrete quadratic give
the Green function of the cycle. -/
theorem cycle_ramp_scaled {j : ZMod n} (hj : j ≠ 0) :
    (ZMod.stdAddChar j * quadraticRamp n (ZMod.stdAddChar j)) * (cycleEnergy j : ℂ) =
      -(2*(n:ℂ)) := by
  let z := ZMod.stdAddChar j
  have h : z * (cycleEnergy j : ℂ) = -(1-z)^2 := by
    rw [cycleEnergy_cast]
    change z * (2 - z - conj z) = _
    rw [mul_sub,cycle_character_unit j]
    ring
  rw [mul_right_comm,show ZMod.stdAddChar j * (cycleEnergy j : ℂ) = _ from h,
    neg_mul,quadraticRamp_root (cycle_character_ne hj) (cycle_character_period _)]

theorem cycle_ramp (j : ZMod n) :
    ZMod.stdAddChar j * quadraticRamp n (ZMod.stdAddChar j) =
      (if j = 0 then quadraticRamp n 1 else 0) - 2*n*(cycleEnergy j : ℂ)⁻¹ := by
  by_cases hj : j = 0
  · simp [hj,AddChar.map_zero_eq_one,cycleEnergy_zero]
  have hi := cycle_ramp_scaled hj
  have hn : (2:ℂ)*n ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have h : (cycleEnergy j : ℂ) ≠ 0 := by
    intro he
    rw [he,mul_zero] at hi
    exact (neg_ne_zero.mpr hn) hi.symm
  rw [ite_eq_right hj,zero_sub,← neg_mul,← div_eq_mul_inv,eq_div_iff h]
  exact hi

theorem cycle_ramp_sum (n : ℕ) [NeZero n] :
    ∑ j : ZMod n, ZMod.stdAddChar j * quadraticRamp n (ZMod.stdAddChar j) = 0 := by
  unfold quadraticRamp
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  have hu := mem_range.mp hk
  rcases lt_or_eq_of_le (show k+1 ≤ n by omega) with h|h
  · calc
      _ = ((k:ℂ)+1)*((n:ℂ)-k-1) * ∑ j : ZMod n, ZMod.stdAddChar j ^ (k+1) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by rw [pow_succ];ring
      _ = _ := by rw [cycle_character_sum h];simp
  · have he : (n:ℂ) - k - 1 = 0 := by rw [← h];push_cast;ring
    simp [he]

/-- Exact singular-axis contribution, including n = 1. -/
theorem cycle_inverse_sum (n : ℕ) [NeZero n] :
    ∑ j : ZMod n, (cycleEnergy j)⁻¹ = ((n:ℝ)^2-1) / 12 := by
  have h := cycle_ramp_sum n
  simp_rw [cycle_ramp,sum_sub_distrib,← mul_sum] at h
  rw [sum_ite_eq' _ 0,ite_eq_left (mem_univ _),quadraticRamp_one] at h
  have hn : (2:ℂ)*n ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne n))
  apply Complex.ofReal_injective
  push_cast
  apply mul_left_cancel₀ hn
  linear_combination -h

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
