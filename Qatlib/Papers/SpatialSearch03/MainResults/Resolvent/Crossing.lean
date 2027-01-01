/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Momenta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Clearing only the zero-mode pole of the secular equation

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


variable {γ B L T x : ℝ}

/-- Signed, dimensionless root equation after isolating the constant Fourier mode. -/
def crossing (n d : ℕ) [NeZero n] (γ x : ℝ) :=
  x * ((∑ m ∈ rest n d, (energy m - x)⁻¹) - (n : ℝ)^d * γ)

@[simp] theorem crossing_zero (n d : ℕ) [NeZero n] (γ : ℝ) :
    crossing n d γ 0 = 0 := by simp [crossing]

theorem crossing_secular (hg : 0 < γ) (h : crossing n d γ x = 1) :
    secular γ n d (γ * x) = 1 := by
  have hx : x ≠ 0 := by
    intro hx
    simp only [hx,crossing_zero,zero_ne_one] at h
  let f : V n d → ℝ := fun m => (energy m - x)⁻¹
  have hs : ∑ m : V n d, f m = (n : ℝ)^d * γ := by
    rw [← add_sum_erase _ f (mem_univ 0)]
    have h0 : f 0 = -x⁻¹ := by simp [f]
    rw [h0,neg_add_eq_sub,sub_eq_iff_eq_add]
    have h' := (mul_eq_one_iff_inv_eq₀ hx).mp h
    exact (sub_eq_iff_eq_add.mp h'.symm).trans (add_comm _ _)
  have hstep : ∀ m : V n d, (γ * dispersion (waveVector n m) - γ * x)⁻¹ =
      γ⁻¹ * f m := by
    intro m
    rw [← mul_sub,mul_inv]
    rfl
  unfold secular
  simp_rw [hstep,← mul_sum,hs]
  have hn := volume_pos n d
  field_simp

theorem crossing_continuous {S : Set ℝ} (γ : ℝ)
    (h : ∀ x ∈ S, ∀ m ∈ rest n d, x < energy m) :
    ContinuousOn (crossing n d γ) S := by
  unfold crossing
  apply continuousOn_id.mul
  refine ContinuousOn.sub ?_ continuousOn_const
  exact continuousOn_finsetSum _ fun m hm => (continuousOn_const.sub continuousOn_id).inv₀
    fun x hx => sub_ne_zero.mpr (h x hx m hm).ne'

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
