/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Example.Input
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# An integer time hitting the envelope at arbitrarily small positive weight
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Example

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt cos sin)
variable {w : ℝ}

/-- Choose the weight so that the prescribed integer is exactly a quarter turn. -/
def chosen (n : ℕ) : ℝ := 1 - cos (pi / (2*n))

/-- Every n≥2 gives a nondegenerate clock, with weight bounded by a
vanishing explicit function of n. -/
theorem chosen_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 < chosen n ∧ chosen n < 1 ∧ chosen n ≤ pi / (2*n) := by
  let x := pi / (2*n)
  have hp : 0 < x := by unfold x;positivity
  have hw : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu : x < pi/2 := by
    unfold x
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (n:ℝ))]
    nlinarith [Real.pi_pos]
  have hs := Real.cos_pos_of_mem_Ioo (x := x) ⟨by linarith [Real.pi_pos],hu⟩
  have ht := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos] : x ≤ pi) hp
  rw [Real.cos_zero] at ht
  have hx := Real.abs_cos_sub_cos_le 0 x
  rw [Real.cos_zero,zero_sub,abs_neg,abs_of_pos hp] at hx
  exact ⟨sub_pos.mpr ht,sub_lt_self _ hs,(le_abs_self _).trans hx⟩

/-- Integer time n is a quarter turn for the actual principal frequency. -/
theorem quarter_time {n : ℕ} (hn : 2 ≤ n) :
    ω (pi/2) (pi/2) (chosen n) * n = pi/2 := by
  have hx : 0 ≤ pi / (2 * (n:ℝ)) := by positivity
  have hw : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu : pi / (2 * (n:ℝ)) ≤ pi := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * (n:ℝ))]
    nlinarith [Real.pi_pos]
  have h : cosine (pi/2) (pi/2) (chosen n) = cos (pi/(2*n)) := by
    rw [cosine,show (pi/2 + pi/2)/2 = pi/2 by ring,sub_self,zero_div,
      Real.cos_zero,Real.cos_pi_div_two,chosen]
    ring
  rw [ω,h,Real.arccos_cos hx hu]
  have hpos : 0 < (n:ℝ) := by positivity
  field_simp

/-- The set of legal integer times realizes arbitrarily small weights. -/
theorem arbitrarily_small {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 2 ≤ n ∧ 0 < chosen n ∧ chosen n < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2:ℝ) (pi/ε))
  have hw : 2 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
  obtain ⟨hp,_,hu⟩ := chosen_bounds hw
  refine ⟨n,hw,hp,hu.trans_lt ?_⟩
  have ht := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hn)
  rw [div_lt_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
  nlinarith [Real.pi_pos]

end Qatlib.Papers.RecurGrover00.MainResults.Example
