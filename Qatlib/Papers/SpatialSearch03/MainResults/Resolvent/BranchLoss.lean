/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FirstBranch
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform overlap loss on the ground and first-excited branches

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


variable {γ x L : ℝ} {w i : V n d}

/-- Each Fourier probability is bounded even when the positive
root lies close to a pole. In that case the trivial bound one suffices. -/
theorem InnerRoot.share_upper (a : InnerRoot γ n d x) (hg : 0 < γ)
    (he : level γ w i = γ*x) (hL : x ≤ 0 ∧ L = 1 ∨ L = 2)
    (m : V n d) (hm : m ∈ rest n d) :
    share γ w i m ≤ (L*|x|)^2 * (energy m)⁻¹ ^ 2 := by
  have hp := rest_pos hm
  have hn : 0 < L := by rcases hL with h|h <;> linarith
  rw [← mul_pow,← div_eq_mul_inv]
  by_cases hl : energy m ≤ L*|x|
  · have hh := (single_le_sum (f:=share γ w i) (fun _ _ => share_nonneg _ _ _ _)
      (mem_univ m)).trans_eq (share_sum γ w i)
    exact hh.trans (one_le_pow₀ ((one_le_div hp).mpr hl))
  have hu : energy m ≤ L * (energy m - x) := by
    rcases hL with h|h
    · rw [h.2];linarith [h.1]
    rw [h] at hl ⊢
    linarith [le_abs_self x]
  have hs := sub_pos.mpr (a.2.1 m hm)
  have h1 : mass γ w i ≤ 1 :=
    (single_le_sum (f:=mass γ w) (fun _ _ => mass_nonneg _ _ _)
      (mem_univ i)).trans_eq (mass_sum γ w)
  rw [share_formula γ w i m (by rw [he];exact a.avoids hg m),he,← mul_sub,
    mul_div_mul_left _ _ hg.ne']
  apply (mul_le_of_le_one_right (sq_nonneg _) h1).trans
  conv_lhs => rw [← sq_abs,abs_div,abs_of_pos hs]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ hs hp]
  linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg x)]

/-- The squared uniform-state overlap is close to one when the
normalized root displacement is small. -/
theorem InnerRoot.loss (a : InnerRoot γ n d x) (hg : 0 < γ)
    (he : level γ w i = γ*x) (hL : x ≤ 0 ∧ L = 1 ∨ L = 2) :
    1 - mass γ w i ≤ (L*|x|)^2 * width n d ^ 2 := by
  have hh := sum_le_sum (s:=rest n d) (a.share_upper hg he hL)
  rw [← mul_sum,← width_sq] at hh
  have hi := share_sum γ w i
  rw [← add_sum_erase _ _ (mem_univ 0),share_zero] at hi
  unfold rest at hh
  linarith

/-- For the branch on the appropriate side of the transition the
overlap loss is at most L² S₂,d / (N times the squared detuning). -/
theorem InnerRoot.transition (a : InnerRoot γ n d x) (hg : 0 < γ)
    (he : level γ w i = γ*x) (hL : x ≤ 0 ∧ L = 1 ∨ L = 2)
    (hd : 0 ≤ x * (latSum1 n d - γ)) :
    (n:ℝ)^d * (latSum1 n d - γ)^2 * (1 - mass γ w i) ≤ L^2 * latSum2 n d := by
  have hv := volume_pos n d
  have hs : 0 ≤ latSum2 n d := by
    apply nonneg_of_mul_nonneg_right _ hv
    rw [← width_sq_volume]
    exact sq_nonneg _
  have hl : 0 ≤ x * ((n:ℝ)^d * (latSum1 n d - γ)) := by
    rw [mul_left_comm]
    exact mul_nonneg hv.le hd
  have hu := pow_le_pow_left₀ hl (a.detuning hg) 2
  have h := mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg L) hs)
  refine (mul_le_mul_of_nonneg_left (a.loss hg he hL)
    (by positivity : 0 ≤ (n:ℝ)^d * (latSum1 n d - γ)^2)).trans ?_
  rw [width_sq_volume,mul_pow L,sq_abs]
  linarith only [h]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
