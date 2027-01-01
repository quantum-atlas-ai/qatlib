/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Between
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SecularSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Clearing two neighboring poles of the finite resolvent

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


variable {γ a b c x : ℝ}

/-- Consecutive distinct poles, with any multiplicities at the endpoints. -/
def Neighbors (γ : ℝ) (n d : ℕ) [NeZero n] (a b : ℝ) : Prop :=
  a < b ∧ (∃ m : V n d, γ * energy m = a) ∧ (∃ m : V n d, γ * energy m = b) ∧
    ∀ m : V n d, γ * energy m ≤ a ∨ b ≤ γ * energy m

/-- A term in the secular equation after multiplication by (x-a)(b-x),
extended continuously to both endpoints. -/
def clearedTerm (a b c x : ℝ) :=
  if c = a then x-b else if c = b then x-a else (x-a)*(b-x)*(c-x)⁻¹

/-- The cleared secular equation has the same roots inside the interval. -/
def cleared (γ : ℝ) (n d : ℕ) [NeZero n] (a b x : ℝ) :=
  (∑ m : V n d, clearedTerm a b (γ * energy m) x) - (n:ℝ)^d * (x-a)*(b-x)

/-- Continuity includes every Fourier mode in each degenerate endpoint space. -/
theorem cleared_continuous (h : Neighbors γ n d a b) :
    ContinuousOn (cleared γ n d a b) (Set.Icc a b) := by
  have hc (m : V n d) : ContinuousOn (clearedTerm a b (γ * energy m)) (Set.Icc a b) := by
    unfold clearedTerm
    by_cases ha : γ * energy m = a
    · simp only [ha,ite_true]
      fun_prop
    by_cases hb : γ * energy m = b
    · simp only [ite_eq_right ha,ite_eq_left hb]
      fun_prop
    simp only [ite_eq_right ha,ite_eq_right hb]
    have hn : ∀ x ∈ Set.Icc a b, γ * energy m - x ≠ 0 := by
      intro x hx
      rcases h.2.2.2 m with he|he
      · exact (sub_neg.mpr ((lt_of_le_of_ne he ha).trans_le hx.1)).ne
      · exact (sub_pos.mpr (hx.2.trans_lt (lt_of_le_of_ne he (Ne.symm hb)))).ne'
    exact ((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub continuousOn_id)).mul ((continuousOn_const.sub continuousOn_id).inv₀ hn)
  unfold cleared
  exact (continuousOn_finsetSum _ fun i _ => hc i).sub (by fun_prop)

/-- Strict signs of the endpoint sums. Each boundary has at least one pole. -/
theorem cleared_signs (h : Neighbors γ n d a b) :
    cleared γ n d a b a < 0 ∧ 0 < cleared γ n d a b b := by
  obtain ⟨hab,⟨i,hi⟩,⟨j,hj⟩,_⟩ := h
  unfold cleared
  simp only [sub_self,mul_zero,zero_mul,sub_zero]
  constructor
  · apply sum_neg'
    · intro m _
      unfold clearedTerm
      split
      · linarith
      · split <;> simp
    · exact ⟨i,mem_univ _,by rw [clearedTerm,ite_eq_left hi];linarith⟩
  · apply sum_pos'
    · intro m _
      unfold clearedTerm
      split
      · simp
      · split
        · linarith
        · simp
    · exact ⟨j,mem_univ _,by rw [clearedTerm,ite_eq_right (show γ * energy j ≠ a by rw [hj]; exact hab.ne'),ite_eq_left hj];linarith⟩

/-- Each interior point avoids all poles. -/
theorem Neighbors.no_poles (h : Neighbors γ n d a b) (hx : x ∈ Set.Ioo a b)
    (m : V n d) : γ * energy m ≠ x :=
  (h.2.2.2 m).elim (fun hl => (hl.trans_lt hx.1).ne) (fun hr => (hx.2.trans_le hr).ne')

/-- Algebraic agreement with the original secular equation in the open interval. -/
theorem cleared_iff (hx : x ∈ Set.Ioo a b) :
    cleared γ n d a b x = 0 ↔ secular γ n d x = 1 := by
  have ha := sub_pos.mpr hx.1
  have hb := sub_pos.mpr hx.2
  have he (m : V n d) :
      clearedTerm a b (γ * energy m) x = (x-a)*(b-x)*(γ*energy m-x)⁻¹ := by
    unfold clearedTerm
    split
    · next h => rw [h,show a-x = -(x-a) by ring,inv_neg];field_simp;ring
    · split
      · next h => rw [h];field_simp
      · rfl
  unfold cleared
  simp_rw [he,← mul_sum]
  rw [secular,← div_eq_inv_mul,div_eq_iff (volume_pos n d).ne',one_mul,
    sub_eq_zero,show (n:ℝ)^d*(x-a)*(b-x) = (x-a)*(b-x)*(n:ℝ)^d by ring,
    mul_right_inj' (mul_pos ha hb).ne']
  rfl

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
