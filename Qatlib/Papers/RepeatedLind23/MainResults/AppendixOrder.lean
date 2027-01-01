/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.AppendixSplit

@[expose] public section

/-!
# The first-order coupling discrepancy in Eq. (A19)

For fixed coupling the estimate is eventual as the interaction time
decreases. The argument also treats a zero interaction exactly.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.ReferenceError.RefTraceError

variable {D : ℕ}

theorem fixed_tail (H V : Operator D) (ω g : ℝ) {τ : ℝ} (ht : 0 ≤ τ) (hs : τ ≤ 1) :
    tail H V ω g τ ≤ τ ^ 2 * tail H V ω g 1 := by
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht hs (by decide : 2 ≤ 4))
    (show 0 ≤ size H V ω g ^ 4 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht hs (by decide : 2 ≤ 3))
    (show 0 ≤ ‖free H ω‖ * size H V ω g ^ 2 by positivity)
  unfold tail
  linarith

theorem first_order {H : Operator D} (hh : H.IsHermitian) (V : Operator D)
    (ω p g : ℝ) (hb : IsDensityOperator (state p)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ δ →
    distance (state p) τ (limiting H V ω τ) (joint H V ω g) ≤
      3 * τ * ‖interaction V‖ ^ 2 := by
  by_cases hV : interaction V = 0
  · refine ⟨1,zero_lt_one,?_⟩
    intro τ _ _
    simp only [distance, limiting, joint, hV, smul_zero, add_zero, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact induced_le (by intros; simp)
  let C := tailRate H V ω + tail H V ω g 1
  let P := ‖interaction V‖ ^ 2
  have hc : 0 ≤ C := add_nonneg (tailRate_nonneg _ _ _) (tail_nonneg _ _ _ _ zero_le_one)
  have hp : 0 < P := pow_pos (norm_pos_iff.mpr hV) 2
  refine ⟨min 1 (min (1 / (g^2+1)) (P / (C+1))),by positivity,?_⟩
  intro τ ht hs
  obtain ⟨hτ,hg,hr⟩ := (show τ ≤ 1 ∧ τ ≤ 1/(g^2+1) ∧ τ ≤ P/(C+1) by simpa using hs)
  have hkg : τ * g ^ 2 ≤ 1 := by
    linarith [(le_div_iff₀ (by positivity)).mp hg]
  have hkr : τ * C ≤ P := by
    linarith [(le_div_iff₀ (by positivity)).mp hr]
  have hd : |τ - τ ^ 2 * g ^ 2| ≤ τ := by
    rw [abs_of_nonneg (by linarith [mul_le_mul_of_nonneg_left hkg ht.le] :
      0 ≤ τ - τ ^ 2 * g ^ 2)]
    exact sub_le_self _ (by positivity)
  refine (mismatch_bound hh V ω p g hb ht).trans ?_
  refine (add_le_add (add_le_add (limiting_tail H V ω ht hτ)
    (fixed_tail H V ω g ht.le hτ)) (mul_le_mul_of_nonneg_right hd (by positivity))).trans ?_
  unfold C P at hkr
  linarith [mul_le_mul_of_nonneg_left hkr ht.le]

/-- Explicit `O(τ ‖B²‖ ‖S‖²)` statement with a step-size threshold for a
thermal ladder coupling that factors as `S ⊗ B`. -/
theorem product_order {H : Operator D} (hh : H.IsHermitian) (V S : Operator D)
    (B : Operator 2) (hB : B.IsHermitian) (hv : interaction V = S ⊗ₖ B)
    (ω p g : ℝ) (hb : IsDensityOperator (state p)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ δ →
    distance (state p) τ (limiting H V ω τ) (joint H V ω g) ≤
      3 * τ * ‖B ^ 2‖ * ‖S‖ ^ 2 := by
  obtain ⟨δ,hd,h⟩ := first_order hh V ω p g hb
  refine ⟨δ,hd,fun τ ht hs => (h τ ht hs).trans ?_⟩
  have he := CStarRing.norm_star_mul_self (x := B)
  rw [Matrix.star_eq_conjTranspose, hB.eq, ← sq] at he
  rw [hv, l2_norm_kronecker, he]
  exact le_of_eq (by ring)

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
