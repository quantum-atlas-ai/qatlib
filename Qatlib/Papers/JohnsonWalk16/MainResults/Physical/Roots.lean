/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Brackets
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Higher
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Monic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Root isolation in the exact tridiagonal model

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Spectrum

open Matrix CubicSpectrum
variable {n γ x z s t : ℝ}

open Set

/-- A sign change of the exact characteristic determinant isolates a
root strictly between the test points. -/
theorem between {u v : ℝ} (h : u < v)
    (hs : (char n γ u < 0 ∧ 0 < char n γ v) ∨ (0 < char n γ u ∧ char n γ v < 0)) :
    ∃ y ∈ Ioo u v, char n γ y = 0 := by
  have hc : Continuous (char n γ) := by
    unfold char continuant
    fun_prop
  rcases hs with hs|hs
  · exact intermediate_value_Ioo h.le hc.continuousOn hs
  · exact intermediate_value_Ioo' h.le hc.continuousOn ⟨hs.2,hs.1⟩

/-- Exactly two distinct roots lie below the common spectral cutoff. -/
def pair (n γ a b : ℝ) : Prop :=
  a < b ∧ b < -5/6 ∧ char n γ a = 0 ∧ char n γ b = 0 ∧
    ∀ x < (-5/6 : ℝ), char n γ x = 0 → x = a ∨ x = b

/-- The two remaining roots exclude any additional eigenvalue of
the restriction in the low-energy window. -/
theorem pair_of_signs {a b : ℝ} (hab : a < b) (hb : b < -5/6)
    (ha' : char n γ a = 0) (hb' : char n γ b = 0)
    (hs : 0 < char n γ (-5/6) ∧ char n γ (-1/2) < 0 ∧ 0 < char n γ 0) :
    pair n γ a b := by
  obtain ⟨c,hc,hc'⟩ := between (by norm_num : (-5/6 : ℝ) < -1/2) (.inr ⟨hs.1,hs.2.1⟩)
  obtain ⟨d,hd,hd'⟩ := between (by norm_num : (-1/2 : ℝ) < 0) (.inl hs.2)
  refine ⟨hab,hb,ha',hb',?_⟩
  intro x hx h
  have hbc := hb.trans hc.1
  have hcd := hc.2.trans hd.1
  rcases exhaustive ha' hb' hc' hd' hab hbc hcd h with he|he|he|he
  · exact .inl he
  · exact .inr he
  · exact False.elim ((hx.trans hc.1).ne he)
  · exact False.elim (((hx.trans hc.1).trans hcd).ne he)

/-- The roots are isolated on either side of the corrected center,
with the other two modes above the cutoff. -/
theorem isolate (hn : 0 < n) (hnz : n*z^2 = 1) (hz : 0 < z) (hb : z ≤ 1/20) :
    ∃ a b, pair n (gammaC n) a b ∧
      a ∈ Ioo (level z (-outerPoint z)) (level z (-innerPoint z)) ∧
      b ∈ Ioo (level z (innerPoint z)) (level z (outerPoint z)) := by
  have hm := magnitude hz hb
  have hp := physical hn hnz
  obtain ⟨a,ha,ha'⟩ := between (n := n) (γ := gammaC n)
    (level_order hz (neg_lt_neg hm.2.1)) (by
      rw [hp,hp]
      exact .inr ⟨outside hz hb (.inr rfl),inside hz hb (.inr rfl)⟩)
  obtain ⟨b,hb₁,hb'⟩ := between (n := n) (γ := gammaC n)
    (level_order hz hm.2.1) (by
      rw [hp,hp]
      exact .inl ⟨inside hz hb (.inl rfl),outside hz hb (.inl rfl)⟩)
  have he := ha.2.trans ((level_order hz (show -innerPoint z < innerPoint z by
    linarith [hm.1])).trans hb₁.1)
  refine ⟨a,b,pair_of_signs he (hb₁.2.trans (cutoff hz hb)) ha' hb' ?_,ha,hb₁⟩
  rw [hp,hp,hp]
  exact upper_signs hz hb

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
