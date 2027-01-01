/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.BitSymmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Squared lengths and covariance of the cubic half-grid shifts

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


/-- Squared length of a displacement. -/
def stepCost (p : HalfPair d) : ℝ := ∑ i, (halfStep p i : ℝ)^2 / 4

/-- Linear term in the squared length of a displaced frequency. -/
def stepLinear (m : Frequency d) (p : HalfPair d) : ℝ :=
  ∑ i, (m i : ℝ) * halfStep p i

theorem stepCost_upper (p : HalfPair 3) : stepCost p ≤ 3/4 := by
  calc
    _ ≤ ∑ _i : Fin 3, (1:ℝ)/4 := by
      refine sum_le_sum fun i _ => ?_
      have h : |(halfStep p i:ℝ)| ≤ 1 := by exact_mod_cast halfStep_le p i
      have he := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs,one_pow] at he
      exact div_le_div_of_nonneg_right he (by norm_num)
    _ = _ := by norm_num

theorem stepCost_sum : ∑ p : HalfPair 3, stepCost p = 24 := by
  unfold stepCost
  rw [sum_comm]
  simp_rw [← sum_div,halfStep_square]
  norm_num

theorem stepLinear_covariance (m : Frequency 3) (i : Fin 3) :
    ∑ p : HalfPair 3, (halfStep p i : ℝ) * stepLinear m p = 32*(m i:ℝ) := by
  unfold stepLinear
  simp_rw [mul_sum]
  rw [sum_comm,sum_eq_single i]
  · calc
      _ = (m i:ℝ) * ∑ p : HalfPair 3, (halfStep p i:ℝ)^2 := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [halfStep_square,mul_comm]
  · intro j _ hj
    calc
      _ = (m j:ℝ) * ∑ p : HalfPair 3, (halfStep p i:ℝ)*halfStep p j := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [halfStep_cross hj.symm,mul_zero]
  · simp

theorem stepLinear_sum_sq (m : Frequency 3) :
    ∑ p : HalfPair 3, (stepLinear m p)^2 = 32 * frequencySq m := by
  calc
    _ = ∑ p : HalfPair 3, ∑ i, (m i:ℝ) * ((halfStep p i:ℝ) * stepLinear m p) := by
      refine sum_congr rfl fun p _ => ?_
      simp_rw [← mul_assoc,← sum_mul]
      exact sq _
    _ = _ := by
      rw [sum_comm,frequencySq,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← mul_sum,stepLinear_covariance]
      ring

theorem fineIndex_sq (m : Frequency d) (p : HalfPair d) :
    frequencySq (fineIndex m p) / 4 = frequencySq m + stepCost p + stepLinear m p := by
  unfold frequencySq stepCost stepLinear
  rw [sum_div,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [fineIndex,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

theorem fineIndex_swap_sq (m : Frequency d) (p : HalfPair d) :
    frequencySq (fineIndex m p.swap) / 4 = frequencySq m + stepCost p - stepLinear m p := by
  rw [fineIndex_sq]
  simp only [stepCost,stepLinear,halfStep_swap,Int.cast_neg,neg_sq,mul_neg,sum_neg_distrib,
    sub_eq_add_neg]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
