/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Slopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Any two different minimizing weights must be the two switching wells
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

private theorem reflected_up (hq : 3 ≤ q) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hu : Best q s u) (hl : u < 1/2) : 0 < V₁ q s (1-u) := by
  have h₀ := hu.2 (1-u) ⟨sub_nonneg.mpr hu.1.2,sub_le_self _ hu.1.1⟩
  have h₁ : (3*(q:ℝ)-2)*(u*(1-u)) ≤ 1 := by
    by_contra! he
    have hh := mul_pos hs.1 (mul_pos_of_neg_of_neg
      (show 4/3*(2*u-1) < 0 by linarith only [hl]) (sub_neg.mpr he))
    linarith only [hh,reflect q s u,h₀]
  have ht : Triple.slope (1-u) = -Triple.slope u := by
    rw [Triple.slope,Triple.slope,sub_sub_cancel,mul_comm (1-u)]
    ring
  have h₂ := stationary (inner hs hu) hu
  have h₃ : 0 < 4*q-8*(3*(q:ℝ)-2)*(u*(1-u)) := by
    linarith only [h₁,show (3:ℝ) ≤ q by exact_mod_cast hq]
  rw [V₁,ht]
  unfold grad at h₂ ⊢
  linarith only [h₂,mul_pos hs.1 h₃]

private theorem additional (hq : 3 ≤ q) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hu : Best q s u) (hl : u < 1/2) :
    ∃ a ∈ Set.Ioo (0:ℝ) 1, 1/2 < a ∧ V₁ q s a = 0 := by
  have h₁ := reflected_up hq hs hu hl
  have h₂ : V₁ q s (1/2) < 0 := by
    rw [V₁,show Triple.slope (1/2)=0 by norm_num [Triple.slope],grad]
    linarith only [mul_neg_of_pos_of_neg hs.1 (gSym_deriv_half_neg q hq)]
  have hh := inner hs hu
  have hi : 1/2 ≤ 1-u := by linarith only [hl]
  have he : Set.Icc (1/2:ℝ) (1-u) ⊆ Set.Ioo 0 1 :=
    fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1,h.2.trans_lt (sub_lt_self _ hh.1)⟩
  have h₃ : ContinuousOn (V₁ q s) (Set.Icc (1/2:ℝ) (1-u)) :=
    fun _ hx => (V₂_eq q s (he hx)).continuousAt.continuousWithinAt
  obtain ⟨a,ha,h⟩ := intermediate_value_Icc hi h₃ (show 0 ∈ Set.Icc _ _ from ⟨h₂.le,h₁.le⟩)
  refine ⟨a,he ha,lt_of_le_of_ne ha.1 ?_,h⟩
  intro e
  rw [← e] at h
  exact h₂.ne h

/-- Equal global minima on opposite sides are the only possible
nonuniqueness in the open interpolation. -/
theorem straddle (hq : 3 ≤ q) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hu : Best q s u) (hv : Best q s v) (huv : u < v) : u < 1/2 ∧ 1/2 < v := by
  have ha := inner hs hu
  have hb := inner hs hv
  have h₁ : V₁ q s u = 0 := stationary ha hu
  have h₂ : V₁ q s v = 0 := stationary hb hv
  obtain ⟨a,hh,hh',he⟩ := between_equal (V₁_eq q s) ha hb huv (hu.value.symm.trans hv.value)
  constructor
  · by_contra! h
    obtain ⟨t,ht,hz⟩ := third_zero q s ha hh' hb hh.1 hh.2 h₁ he h₂
    have h₃ : 0 < Triple.third t := by
      have h₄ : 0 < 2*t-1 := by linarith only [h,ht.1]
      have h₅ := mul_pos (ha.1.trans ht.1) (sub_pos.mpr (ht.2.trans hb.2))
      unfold Triple.third
      positivity
    have h₆ : 0 < 24*(q:ℝ)-16 := by
      linarith only [show (3:ℝ) ≤ q by exact_mod_cast hq]
    exact (add_pos (mul_pos (sub_pos.mpr hs.2) h₃) (mul_pos hs.1 h₆)).ne' hz
  · by_contra! h
    obtain ⟨b,hb',ht,h₃⟩ := additional hq hs hu (huv.trans_le h)
    exact no_four q hs.2 ha hh' hb hb' hh.1 hh.2 (h.trans_lt ht) h₁ he h₂ h₃

/-- Along the closed interpolation, distinct minimizers identify the
unique switch. No assumption on the finite-size minimizing times is used. -/
theorem switch_of_two (hq : 3 ≤ q) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hu : Best q s u) (hv : Best q s v) (huv : u < v) : Crossing q s := by
  have h₀ : 0 < s := by
    rcases hs.1.eq_or_lt with h|h
    · subst s
      linarith only [initial_best hu,initial_best hv,huv]
    exact h
  have h₁ : s < 1 := by
    rcases hs.2.eq_or_lt with h|h
    · subst s
      linarith only [final_best hu,final_best hv,huv]
    exact h
  exact ⟨⟨h₀,h₁⟩,u,v,hu,hv,straddle hq ⟨h₀,h₁⟩ hu hv huv⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
