/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.TailComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Folding the two ends of the periodic rows, including the even midpoint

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

def planarWinding (n : ℕ) :=
  (∑ k ∈ Ico 1 n, 2 * sliceWeight ((k:ℝ)/n) * sliceTail n ((k:ℝ)/n)) / n

def windingConstant : ℝ := ∑' k : ℕ, limitWinding k

theorem finiteWinding_symm (n : ℕ) [NeZero n] {k : ℕ} (hk : k ∈ Ico 1 n) :
    finiteWinding n (n-k) = finiteWinding n k := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [finiteWinding_eq,finiteWinding_eq,Nat.cast_sub (mem_Ico.mp hk).2.le,
    ← one_sub_div hn,sliceWeight,sliceWeight,sliceTail,sliceTail,slice_symmetric]

theorem fold_pair (n : ℕ) [NeZero n] {k : ℕ} (hk : k ∈ Ico 1 n) :
    foldedWinding n k + foldedWinding n (n-k) = finiteWinding n k := by
  rw [foldedWinding,foldedWinding,finiteWinding_symm n hk]
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  split_ifs <;> first | omega | ring

theorem folded_support (hn : 0 < n) (k : ℕ) (hk : k ∉ Ico 1 n) :
    foldedWinding n k = 0 := by
  by_cases h : k = 0
  · simp [h,foldedWinding,finiteWinding,windingWeight]
  rw [mem_Ico] at hk
  simp only [foldedWinding,ite_eq_right (show ¬ 2*k < n by omega),
    ite_eq_right (show ¬ 2*k = n by omega)]

theorem planarWinding_eq (n : ℕ) [NeZero n] :
    planarWinding n = ∑' k, foldedWinding n k := by
  rw [tsum_eq_sum (folded_support (NeZero.pos n))]
  have h := sum_congr (s₁:=Ico 1 n) (s₂:=Ico 1 n) rfl (fun _ hk => fold_pair n hk)
  rw [sum_add_distrib,reflect_positive] at h
  rw [show ∑ k ∈ Ico 1 n, foldedWinding n k = (∑ k ∈ Ico 1 n, finiteWinding n k) / 2 by
    linarith,planarWinding,sum_div,sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [finiteWinding_eq]
  ring

theorem limitWinding_summable : Summable limitWinding := by
  refine Summable.of_norm_bounded
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < (5:ℕ))).mul_left 120) ?_
  intro k
  rw [Real.norm_eq_abs,← div_eq_mul_inv]
  rcases Nat.eq_zero_or_pos k with h|h
  · simp [h,limitWinding]
  · exact tail_winding_bound h

def windingError : ℝ := windingBudget * ∑' k : ℕ, ((k:ℝ)^2)⁻¹

theorem windingError_nonneg : 0 ≤ windingError :=
  mul_nonneg windingBudget_pos.le (tsum_nonneg fun _ => by positivity)

/-- Summing the uniform estimates still leaves an O(1/n²) remainder. -/
theorem planarWinding_error (n : ℕ) [NeZero n] :
    |planarWinding n - windingConstant| ≤ windingError / (n:ℝ)^2 := by
  have hn := NeZero.pos n
  have hf : Summable (foldedWinding n) := summable_of_ne_finset_zero (folded_support hn)
  have ht := hf.sub limitWinding_summable
  have hb := (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2:ℕ))).mul_left
    (windingBudget / (n:ℝ)^2)
  rw [planarWinding_eq,windingConstant,← hf.tsum_sub limitWinding_summable,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ht.norm).trans ?_
  refine (ht.norm.tsum_le_tsum (fun k => ?_) hb).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact folded_winding_bound hn k
  · rw [tsum_mul_left,windingError]
    ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
