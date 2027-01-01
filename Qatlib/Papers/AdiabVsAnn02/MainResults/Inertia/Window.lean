/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Brackets
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeRange
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Extending a point certificate to a whole rounding interval

Both endpoint Hamiltonians are positive. Comparing their interpolation
coefficients multiplicatively is sharper here than applying an absolute
operator-norm error separately to both spectral levels.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

open Coherent Matrix Tunneling QuantumSpike

namespace Bracket

variable {n : ℕ} {s t a b c d r R : ℝ}

private theorem compare (h₁ : r*(1-t) ≤ 1-s) (h₂ : r*t ≤ s)
    (h₃ : 1-s ≤ R*(1-t)) (h₄ : s ≤ R*t)
    (x : Fin (n+1) → ℝ) (hx : mass x = 1) :
    r * mean x (spikeField n 1 t) ≤ mean x (spikeField n 1 s) ∧
      mean x (spikeField n 1 s) ≤ R * mean x (spikeField n 1 t) := by
  have hp := (driver_range x hx).1
  have hq := (problem_range x hx).1
  simp only [spikeField,one_smul,mean_add,mean_smul,mul_add,← mul_assoc]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right h₁ hp) (mul_le_mul_of_nonneg_right h₂ hq),
    add_le_add (mul_le_mul_of_nonneg_right h₃ hp) (mul_le_mul_of_nonneg_right h₄ hq)⟩

/-- A lower bound for the gap at a nearby point s. Only the known
upper bound on the ground level and lower bound on the next level at t
are required. -/
theorem nearby (h : Bracket n t a b c d) (hn : 0 < n) (hr : 0 ≤ r) (hR : 0 < R)
    (h₁ : r*(1-t) ≤ 1-s) (h₂ : r*t ≤ s) (h₃ : 1-s ≤ R*(1-t)) (h₄ : s ≤ R*t) :
    r*c - R*b < spikeFieldGap n 1 s := by
  have hc : 2 ≤ Fintype.card (Fin (n+1)) := by rw [Fintype.card_fin];omega
  obtain ⟨v,hv,_,hp⟩ := separated (spikeField_isHermitian n 1 t) hc
  obtain ⟨u,hu,_⟩ := separated (spikeField_isHermitian n 1 s) hc
  obtain ⟨_,hb,hl,_⟩ := h v hv
  have hm : mean u (spikeField n 1 s) < R*b :=
    (hu.2 v hv.1).trans_lt (((compare h₁ h₂ h₃ h₄ v hv.1).2).trans_lt
      (mul_lt_mul_of_pos_left hb hR))
  have hh : r*c ≤ mean u (spikeField n 1 s) + spikeFieldGap n 1 s := by
    refine second_level (spikeField_isHermitian n 1 s) hc v _ ?_ hu
    intro z hz
    by_contra! he
    have ha : excess (spikeField n 1 s) (r*c) z < 0 := sub_neg.mpr he
    obtain ⟨y,hy,ho,he'⟩ := witness hz ha
    have hk := hp y hy
    rw [ho] at hk
    have hw : c ≤ mean y (spikeField n 1 t) := by
      unfold spikeFieldGap at hl
      linarith only [hl,hk]
    exact he'.not_ge ((mul_le_mul_of_nonneg_left hw hr).trans (compare h₁ h₂ h₃ h₄ y hy).1)
  linarith only [hh,hm]

end Bracket

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
