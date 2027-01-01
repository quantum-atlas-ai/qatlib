/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency.Spacing
public import Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency.Cycles

@[expose] public section

/-!
# Resolving both signs by a uniform cosine gap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound (Table)

variable {n k d : ℕ}

open Real

/-- Remove the whole turns contributed by the large diagonal term
and the integer part of the small rational correction. -/
def fraction (k d : ℕ) : ℝ :=
  ((k%d:ℕ):ℝ)/d - (target k d - cycles k d)

theorem periodic (k : ℕ) (hd : 0 < d) :
    cos (2*π*cycles k d) = cos (2*π*fraction k d) := by
  have he : ((k%d:ℕ):ℝ) + d*((k/d:ℕ):ℝ) = k := by exact_mod_cast Nat.mod_add_div k d
  have hq : (k:ℝ)/d = ((k%d:ℕ):ℝ)/d + ((k/d:ℕ):ℝ) := by
    field_simp
    linarith only [he]
  have h : 2*π*cycles k d = 2*π*fraction k d + ((base k*d+k/d:ℕ):ℝ)*(2*π) := by
    rw [fraction,target,hq,Nat.cast_add,Nat.cast_mul]
    ring
  rw [h,cos_add_nat_mul_two_pi]

theorem half (hd : 8 ≤ d) :
    7/16 ≤ ((d/2:ℕ):ℝ)/d ∧ ((d/2:ℕ):ℝ)/d ≤ 1/2 := by
  have hh : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hh]
    exact_mod_cast (show 7*d ≤ d/2*16 by omega)
  · rw [div_le_div_iff₀ hh (by norm_num)]
    exact_mod_cast (show d/2*2 ≤ 1*d by omega)

private theorem near_zero {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ π/3) :
    1/2 ≤ cos x := by
  rw [←cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi hx (by linarith only [pi_pos]) hu

/-- The encoded sign has a constant margin independent of the number
of addresses. The first case corresponds to a whole turn, the second
to a half turn. -/
theorem margin (hd : 8 ≤ d) {b : Bool} (h : k % d = residue b d) :
    if b then 1/2 ≤ cos (2*π*cycles k d) else cos (2*π*cycles k d) ≤ -1/2 := by
  obtain ⟨hl,hu⟩ := deviation k (show 0 < d by omega)
  rw [periodic k (by omega),fraction,h]
  cases b with
  | true =>
    simp only [residue,ite_true,Nat.cast_zero,zero_div,zero_sub,mul_neg,cos_neg]
    apply near_zero (mul_nonneg (by positivity) hl)
    linarith only [mul_le_mul_of_nonneg_left hu pi_pos.le,pi_pos]
  | false =>
    simp only [residue,Bool.false_eq_true,ite_false]
    let x := 2*π*(((d/2:ℕ):ℝ)/d - (target k d - cycles k d))
    obtain ⟨h₀,h₁⟩ := half hd
    have ha : 0 ≤ π-x := by
      unfold x
      linarith only [mul_le_mul_of_nonneg_left h₁ pi_pos.le,mul_nonneg pi_pos.le hl]
    have hb : π-x ≤ π/3 := by
      unfold x
      linarith only [mul_le_mul_of_nonneg_left h₀ pi_pos.le,
        mul_le_mul_of_nonneg_left hu pi_pos.le,pi_pos]
    have hc := near_zero ha hb
    rw [cos_pi_sub] at hc
    change cos x ≤ -1/2
    linarith only [hc]

end Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency
