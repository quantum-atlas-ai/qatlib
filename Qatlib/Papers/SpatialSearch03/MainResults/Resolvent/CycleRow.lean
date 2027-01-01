/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CyclePoisson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Summing a nonsingular row of the two-dimensional dispersion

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

def rowDecay (s : ℝ) := exp (-(2*arsinh s))
def rowWeight (s : ℝ) := (4*s*Real.sqrt (1+s^2))⁻¹
def rowTail (n : ℕ) (s : ℝ) := (exp (2*n*arsinh s) - 1)⁻¹

theorem rowDecay_sinh (s : ℝ) :
    1 - rowDecay s = 2 * exp (-arsinh s) * s := by
  have h := sinh_arsinh s
  have he : exp (-arsinh s) * exp (arsinh s) = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  rw [Real.sinh_eq] at h
  rw [rowDecay,show -(2*arsinh s) = -arsinh s + -arsinh s by ring,exp_add]
  linear_combination 2 * exp (-arsinh s) * h - he

theorem rowDecay_cosh (s : ℝ) :
    1 + rowDecay s = 2 * exp (-arsinh s) * Real.sqrt (1+s^2) := by
  have h := cosh_arsinh s
  have he : exp (-arsinh s) * exp (arsinh s) = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  rw [Real.cosh_eq] at h
  rw [rowDecay,show -(2*arsinh s) = -arsinh s + -arsinh s by ring,exp_add]
  linear_combination 2 * exp (-arsinh s) * h - he

theorem rowDecay_sq (s : ℝ) : (1 - rowDecay s)^2 = rowDecay s * (4*s^2) := by
  rw [rowDecay_sinh,rowDecay,show -(2*arsinh s) = -arsinh s + -arsinh s by ring,exp_add]
  ring

theorem rowDecay_complement (s : ℝ) :
    1 - rowDecay s ^ 2 = rowDecay s * (4*s*Real.sqrt (1+s^2)) := by
  rw [show 1 - rowDecay s ^ 2 = (1-rowDecay s)*(1+rowDecay s) by ring,
    rowDecay_sinh,rowDecay_cosh,rowDecay,
    show -(2*arsinh s) = -arsinh s + -arsinh s by ring,exp_add]
  ring

theorem rowDecay_ratio (n : ℕ) [NeZero n] {s : ℝ} (hs : 0 < s) :
    (1 + rowDecay s ^ n) / (1 - rowDecay s ^ n) = 1 + 2 * rowTail n s := by
  have hn := NeZero.pos n
  have hp : 1 < exp (2*n*arsinh s) :=
    Real.one_lt_exp_iff.mpr (mul_pos (by positivity) (Real.arsinh_pos_iff.mpr hs))
  have hu : rowDecay s ^ n = (exp (2*n*arsinh s))⁻¹ := by
    rw [rowDecay,← exp_nat_mul,show (n:ℝ) * -(2*arsinh s) = -(2*n*arsinh s) by ring,exp_neg]
  rw [hu,rowTail]
  have h : exp (2*n*arsinh s) - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have he := exp_pos (2*n*arsinh s)
  rw [show 1 - (exp (2*n*arsinh s))⁻¹ =
    (exp (2*n*arsinh s)-1)/exp (2*n*arsinh s) by field_simp]
  field_simp
  ring

theorem cycle_row (n : ℕ) [NeZero n] {s : ℝ} (hs : 0 < s) :
    ∑ j : ZMod n, (4*s^2 + cycleEnergy j)⁻¹ =
      n * rowWeight s * (1 + 2 * rowTail n s) := by
  have h0 : 0 < rowDecay s := exp_pos _
  have h1 : rowDecay s < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (by norm_num) (arsinh_pos_iff.mpr hs)))
  have hn := NeZero.pos n
  have hu : 0 < 1 - rowDecay s ^ n :=
    sub_pos.mpr (pow_lt_one₀ h0.le h1 (NeZero.ne n))
  have h := cycle_poisson n h0 h1
  simp_rw [rowDecay_sq,← mul_add,mul_inv,← mul_sum] at h
  rw [rowDecay_complement] at h
  rw [← rowDecay_ratio n hs,rowWeight]
  rw [show (1-rowDecay s^n)*(rowDecay s * (4*s*Real.sqrt (1+s^2))) *
    ((rowDecay s)⁻¹ * ∑ j : ZMod n, (4*s^2+cycleEnergy j)⁻¹) =
    (∑ j : ZMod n, (4*s^2+cycleEnergy j)⁻¹) *
      ((4*s*Real.sqrt (1+s^2))*(1-rowDecay s^n)) by field_simp] at h
  apply mul_right_cancel₀ (show (4*s*Real.sqrt (1+s^2))*(1-rowDecay s^n) ≠ 0 by positivity)
  rw [h]
  field_simp

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
