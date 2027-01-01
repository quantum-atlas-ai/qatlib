/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PairedLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Positive contribution at zero and bounds on all other cubic modes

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

open scoped Classical

theorem stepCost_pos {p : HalfPair 3} (h : p.1 ≠ p.2) : 0 < stepCost p := by
  obtain ⟨i,hi⟩ : ∃ i, p.1 i ≠ p.2 i := by
    by_contra! he
    exact h (funext he)
  have hu : halfStep p i ≠ 0 := by
    unfold halfStep
    cases ha : p.1 i <;> cases hb : p.2 i <;> simp [ha,hb,bitValue] at hi ⊢
  unfold stepCost
  exact sum_pos' (fun _ _ => by positivity) ⟨i,mem_univ _,by positivity⟩

theorem pairedLimit_zero (p : HalfPair 3) :
    pairedLimit 0 p = (stepCost p)⁻¹ := by
  have hg (m : Frequency 3) : 4 * (frequencySq m)⁻¹ = (frequencySq m / 4)⁻¹ := by
    rw [inv_div,div_eq_mul_inv]
  rw [pairedLimit,hg,hg,fineIndex_sq,fineIndex_swap_sq,frequencySq_zero]
  have h : stepLinear 0 p = 0 := by simp [stepLinear]
  rw [h,zero_add,add_zero,sub_zero,_root_.inv_zero,sub_zero]
  ring

/-- The 56 nonzero displacements at the origin each contribute at least 4/3. -/
theorem cubicLayer_zero : (56:ℝ) * (4/3) ≤ cubicLayer 0 := by
  have h (p : HalfPair 3) :
      4/3 - (if p.1 = p.2 then 4/3 else 0) ≤ pairedLimit 0 p := by
    rw [pairedLimit_zero]
    split
    · rw [sub_self]
      exact inv_nonneg.mpr (sum_nonneg fun _ _ => by positivity)
    · next hp =>
      rw [sub_zero]
      exact (show (4:ℝ)/3 = (3/4)⁻¹ by norm_num).le.trans
        (inv_anti₀ (stepCost_pos hp) (stepCost_upper p))
  unfold cubicLayer
  refine le_trans ?_ (sum_le_sum fun p _ => h p)
  rw [sum_sub_distrib,sum_const,card_univ,halfPair_size,nsmul_eq_mul,Fintype.sum_prod_type]
  norm_num [HalfBits]

theorem cubicLayer_estimate {m : Frequency 3} {b : ℝ} (hq : 1 ≤ frequencySq m)
    (hb : b ≤ 0) (h : (b+24)*(frequencySq m+3/4) ≤ 32*frequencySq m) :
    b ≤ cubicLayer m := by
  have hp := zero_lt_one.trans_le hq
  have hm : m ≠ 0 := by
    intro he
    rw [he,frequencySq_zero] at hp
    exact lt_irrefl _ hp
  have hu := (le_div_iff₀ (show 0 < frequencySq m+3/4 by linarith)).mpr h
  have hl : 1 ≤ frequencySq m ^ 2 :=
    by simpa using pow_le_pow_left₀ zero_le_one hq 2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith [cubicLayer_lower hm,mul_le_mul_of_nonpos_right hl hb]

theorem cubicLayer_nonneg {m : Frequency 3} (h : m ∉ integerCube 3 1) :
    0 ≤ cubicLayer m := by
  have hl := frequencySq_lower h
  norm_num at hl
  exact cubicLayer_estimate (by linarith) le_rfl (by linarith)

theorem cubicLayer_axis {m : Frequency 3} (hm : m ≠ 0) : -6 ≤ cubicLayer m :=
  cubicLayer_estimate (frequencySq_one hm) (by norm_num) (by linarith [frequencySq_one hm])

theorem cubicLayer_off_axis {m : Frequency 3} (hm : m ∈ integerShell 3 0)
    (ha : m ∉ axialModes 3) : -1 ≤ cubicLayer m := by
  have hq := off_axis hm ha
  exact cubicLayer_estimate (by linarith) (by norm_num) (by linarith)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
