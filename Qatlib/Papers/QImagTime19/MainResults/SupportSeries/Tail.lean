/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportSeries.Product
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Weighted support control implies a uniform estimate after truncation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportSeries

open Finset

variable {J : Type} [DecidableEq J] {S T : Finset J} {i : J}
  {f g : Finset J → ℂ}
variable [Fintype J]

/-- A sparse family may omit small supports only when their Boolean
coefficient vanishes. This will account for disconnected sets. -/
theorem tail (R : Finset (Finset J)) (h : ℕ)
    (hz : ∀ S ∉ R, S.card < h → coeff f S = 0) :
    2^h * ‖f univ - ∑ S ∈ R, coeff f S‖ ≤ mass f := by
  have hv : ∑ S : Finset J, coeff f S = f univ := by
    simpa using recover f univ
  have he : f univ - ∑ S ∈ R, coeff f S = ∑ S ∈ univ \ R, coeff f S := by
    rw [sum_sdiff_eq_sub (subset_univ R),hv]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show univ \ R ⊆ univ from sdiff_subset)
    (f := fun S => 2^S.card * ‖coeff f S‖) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro S hS
  rcases lt_or_ge S.card h with hs|hs
  · simp [hz S (mem_sdiff.mp hS).2 hs]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (norm_nonneg _)

/-- The tail after h=q+l terms is at most 2^(-l) when the root
capacity is at most 2^q. -/
theorem truncate (R : Finset (Finset J)) {q l : ℕ}
    (hm : mass f ≤ 2^q) (hz : ∀ S ∉ R, S.card < q + l → coeff f S = 0) :
    ‖f univ - ∑ S ∈ R, coeff f S‖ ≤ 1 / 2^l := by
  have h := (tail R _ hz).trans hm
  rw [pow_add,mul_assoc] at h
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) (by positivity)

end Qatlib.Papers.QImagTime19.MainResults.SupportSeries
