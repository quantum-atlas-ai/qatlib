/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Two-sided control of the finite secular remainder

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

/-- Remainder after exact subtraction of the finite first moment. -/
def remainder (n d : ℕ) [NeZero n] (x : ℝ) :=
  ∑ m ∈ rest n d, (energy m * (energy m - x))⁻¹

theorem crossing_expand (γ : ℝ) (h : ∀ m ∈ rest n d, x < energy m) :
    crossing n d γ x =
      x^2 * remainder n d x - x * ((n : ℝ)^d * (γ - latSum1 n d)) := by
  have he : ∑ m ∈ rest n d, (energy m - x)⁻¹ =
      (n : ℝ)^d * latSum1 n d + x * remainder n d x := by
    rw [← mean_sum,remainder,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    have he := rest_pos hm
    have hs := sub_pos.mpr (h m hm)
    field_simp
    ring
  rw [crossing,he]
  ring

theorem kernel_sandwich {e : ℝ} (he : 0 < e) (h : 2 * |x| ≤ e) :
    e⁻¹ ^ 2 / 2 ≤ (e * (e - x))⁻¹ ∧ (e * (e - x))⁻¹ ≤ 2 * e⁻¹ ^ 2 := by
  have hs : 0 < e - x := by linarith [le_abs_self x]
  constructor
  · field_simp
    nlinarith [neg_le_abs x]
  · field_simp
    nlinarith [le_abs_self x]

theorem remainder_sandwich (h : ∀ m ∈ rest n d, 2 * |x| ≤ energy m) :
    width n d ^ 2 / 2 ≤ remainder n d x ∧ remainder n d x ≤ 2 * width n d ^ 2 := by
  rw [width_sq,sum_div,mul_sum]
  exact ⟨sum_le_sum (fun m hm => (kernel_sandwich (rest_pos hm) (h m hm)).1),
    sum_le_sum (fun m hm => (kernel_sandwich (rest_pos hm) (h m hm)).2)⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
