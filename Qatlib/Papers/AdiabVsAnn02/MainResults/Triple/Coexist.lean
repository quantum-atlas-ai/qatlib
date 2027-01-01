/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two competing scalar minima meet at an interior interpolation point
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

/-- Coexistence of minimizing weights on opposite sides of the center. -/
def Crossing (q : ℕ) (s : ℝ) := s ∈ Set.Ioo (0:ℝ) 1 ∧
  ∃ u v, Best q s u ∧ Best q s v ∧ u < 1/2 ∧ 1/2 < v

private theorem equal_sides (q : ℕ) :
    ∃ s ∈ Set.Icc (0:ℝ) 1,
      side q (Set.Icc 0 (37/80)) s = side q (Set.Icc (37/80) 1) s := by
  let A := Set.Icc (0:ℝ) (37/80)
  let B := Set.Icc (37/80:ℝ) 1
  have hA : IsCompact A := isCompact_Icc
  have hB : IsCompact B := isCompact_Icc
  have ha : (0:ℝ) ∈ A := ⟨le_rfl,by norm_num⟩
  have hb : (1/2:ℝ) ∈ B := by constructor <;> norm_num
  have he₀ : side q B 0 ≤ side q A 0 := by
    obtain ⟨u,hu,he⟩ := attain q 0 hA ⟨_,ha⟩
    rw [he]
    refine (side_le q 0 hB hb).trans ?_
    simpa only [V,sub_zero,one_mul,zero_mul,add_zero,middle] using (K_range u).1
  have he₁ : side q A 1 ≤ side q B 1 := by
    obtain ⟨u,hu,he⟩ := attain q 1 hB ⟨_,hb⟩
    rw [he]
    refine (side_le q 1 hA ha).trans ?_
    simpa [V,gSym_zero] using gSym_nonneg _ (Nat.cast_nonneg q) u
      ((show (0:ℝ) ≤ 37/80 by norm_num).trans hu.1) hu.2
  have hz : 0 ∈ Set.Icc (side q A 1-side q B 1) (side q A 0-side q B 0) :=
    ⟨sub_nonpos.mpr he₁,sub_nonneg.mpr he₀⟩
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc' zero_le_one
    ((continuous_side q hA).sub (continuous_side q hB)).continuousOn hz
  exact ⟨s,hs,sub_eq_zero.mp h⟩

/-- For every q ≥ 3 the critical parameter really exists. This uses
the full scalar interval, including the endpoint competitors. -/
theorem crossing_exists (hq : 3 ≤ q) : ∃ s, Crossing q s := by
  obtain ⟨s,hs,he⟩ := equal_sides q
  have h₀ : (0:ℝ) ≤ 37/80 := by norm_num
  have h₁ : (37/80:ℝ) ≤ 1 := by norm_num
  obtain ⟨u,hu,hu'⟩ := attain q s isCompact_Icc (Set.nonempty_Icc.mpr h₀)
  obtain ⟨v,hv,hv'⟩ := attain q s isCompact_Icc (Set.nonempty_Icc.mpr h₁)
  have hvu := hu'.symm.trans (he.trans hv')
  have hb : Best q s u := by
    refine ⟨⟨hu.1,hu.2.trans h₁⟩,fun w hw => ?_⟩
    rcases le_total w (37/80) with h|h
    · exact hu'.symm.trans_le (side_le q s isCompact_Icc ⟨hw.1,h⟩)
    · exact (hvu.trans hv'.symm).trans_le (side_le q s isCompact_Icc ⟨h,hw.2⟩)
  have hc : Best q s v := ⟨⟨h₀.trans hv.1,hv.2⟩,fun w hw => hvu.symm.trans_le (hb.2 w hw)⟩
  have hl : u < 1/2 := by linarith only [hu.2]
  have hsp : 0 < s := by
    rcases hs.1.eq_or_lt with h|h
    · subst s
      exact ((initial_best hb).not_lt hl).elim
    exact h
  have hsm : s < 1 := by
    rcases hs.2.eq_or_lt with h|h
    · subst s
      linarith only [final_best hc,hv.1]
    exact h
  exact ⟨s,⟨hsp,hsm⟩,u,v,hb,hc,hl,right_of_cut hq hsp hc hv.1⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
