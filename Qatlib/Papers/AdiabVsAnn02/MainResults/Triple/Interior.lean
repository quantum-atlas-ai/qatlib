/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Transition
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Both selected wells are interior throughout the open interpolation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

private theorem line_upper (q : ℕ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    gSym q u ≤ bound q*u := by
  have h₁ := hu.1
  have h₂ := sub_nonneg.mpr hu.2
  have h₃ := sub_le_self (1:ℝ) hu.1
  have h₄ : 4*q*(1-u)^2+4*u*(1-u)+4/3*u^2 ≤ bound q := by
    unfold bound
    have h := hu.2
    calc
      _ ≤ 4*(q:ℝ)*1^2+4*1*1+4/3*1^2 := by gcongr
      _ ≤ _ := by linarith
  unfold gSym
  linarith only [mul_le_mul_of_nonneg_right h₄ hu.1]

private theorem test_zero (q : ℕ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, V q s u < V q s 0 := by
  let a := (1-s)/bound q
  have hq : 0 < bound q := by unfold bound; positivity
  have hp : 0 < a := div_pos (sub_pos.mpr hs.2) hq
  have ha : a ≤ 1/2 := by
    apply (div_le_iff₀ hq).mpr
    unfold bound
    linarith only [hs.1,Nat.cast_nonneg (α := ℝ) q]
  have h₂ : a^2 ≤ 1/4 := by linarith only [pow_le_pow_left₀ hp.le ha 2]
  have hu : a^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,h₂.trans (by norm_num)⟩
  have hr : a/2 ≤ √(a^2*(1-a^2)) := by
    apply le_sqrt (by positivity) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.2)) |>.mpr
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg a),sq_nonneg a]
  have h₃ := (mul_le_of_le_one_left (gSym_nonneg _ (Nat.cast_nonneg q) _ hu.1 hu.2)
    hs.2.le).trans (line_upper q hu)
  have h₄ : bound q*a = 1-s := mul_div_cancel₀ _ hq.ne'
  refine ⟨a^2,hu,?_⟩
  simp only [V,K,gSym_zero,zero_mul,sqrt_zero,mul_zero,sub_zero,add_zero]
  linarith only [h₃,congrArg (· * a) h₄,mul_le_mul_of_nonneg_left hr (sub_pos.mpr hs.2).le,
    mul_pos (sub_pos.mpr hs.2) hp]

/-- Every global minimizing weight belongs to the open interval
at every strictly interior interpolation point. -/
theorem inner (hs : s ∈ Set.Ioo (0:ℝ) 1) (hb : Best q s u) : u ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨v,hv,he⟩ := test_zero q hs
  have h := (hb.2 v hv).trans_lt he
  constructor
  · exact lt_of_le_of_ne hb.1.1 (fun h₀ => h.ne (by rw [h₀]))
  · apply lt_of_le_of_ne hb.1.2
    intro h₁
    subst u
    norm_num [V,K,gSym] at h
    linarith only [h,hs.1]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
