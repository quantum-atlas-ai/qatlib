/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Penalty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointwise tilted-cost estimates uniform across the two compact supports
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

/-- A common pair of constants controls both signs of the cost difference. -/
def Supports (q : ℕ) (a b : ℝ) :=
  ∀ s ∈ Set.Icc (0:ℝ) (9/10), ∀ u ∈ Set.Icc (0:ℝ) 1,
    (u ≤ 37/80 → a ≤ margin q s u+b*(V q s u-bottom q s)) ∧
    (37/80 ≤ u → a ≤ -margin q s u+b*(V q s u-bottom q s))

private theorem one_side (q : ℕ) {I : Set ℝ} (hi : IsCompact I) (hne : I.Nonempty)
    (hs : I ⊆ Set.Icc (0:ℝ) 1) (z : ℝ)
    (hp : ∀ s ∈ Set.Icc (0:ℝ) (9/10), ∀ u ∈ I, Best q s u → 0 < z*(K u-ridge q)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ s ∈ Set.Icc (0:ℝ) (9/10), ∀ u ∈ I,
        a ≤ z*margin q s u+b*(V q s u-bottom q s) := by
  let A := Set.Icc (0:ℝ) (9/10)
  have hA : IsCompact A := isCompact_Icc
  have hA' : A.Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  let f := fun p : ℝ × ℝ => z*margin q p.1 p.2
  let g := fun p : ℝ × ℝ => V q p.1 p.2-bottom q p.1
  have hf : Continuous f := by
    unfold f margin
    exact continuous_const.mul (((continuous_reference q).comp continuous_fst).sub
      (show Continuous (fun p : ℝ × ℝ => p.1*gSym q p.2) by unfold gSym; fun_prop))
  have hg : Continuous g := (continuous_V q).sub ((continuous_bottom q).comp continuous_fst)
  have hg₀ : ∀ p ∈ A ×ˢ I, 0 ≤ g p :=
    fun p h => sub_nonneg.mpr (bottom_le q p.1 (hs h.2))
  have hp' : ∀ p ∈ A ×ˢ I, g p = 0 → 0 < f p := by
    rintro ⟨s,u⟩ ⟨h₁,h₂⟩ h₃
    have he : V q s u = bottom q s := sub_eq_zero.mp h₃
    have hb : Best q s u := ⟨hs h₂,fun v hv => he.trans_le (bottom_le q s hv)⟩
    change 0 < z*margin q s u
    rw [margin_at hb,mul_left_comm]
    exact mul_pos (by linarith only [h₁.2]) (hp s h₁ u h₂ hb)
  obtain ⟨a,b,ha,hb,h⟩ := penalize (hA.prod hi) (hA'.prod hne) f g hf hg hg₀ hp'
  exact ⟨a,b,ha,hb,fun s h₁ u h₂ => h (s,u) ⟨h₁,h₂⟩⟩

/-- The constants may depend on the fixed integer q. They work at
every interpolation point in the stated range and every weight. -/
theorem supports (hq : 3 ≤ q) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Supports q a b := by
  have h₀ : (0:ℝ) ≤ 37/80 := by norm_num
  have h₁ : (37/80:ℝ) ≤ 1 := by norm_num
  obtain ⟨a,b,ha,hb,hl⟩ := one_side q isCompact_Icc (Set.nonempty_Icc.mpr h₀)
    (fun _ h => ⟨h.1,h.2.trans h₁⟩) 1 (by
      intro s hs u hu h
      rw [one_mul]
      exact sub_pos.mpr (above hq hs.1 h (by linarith only [hu.2])))
  obtain ⟨c,d,hc,hd,hr⟩ := one_side q isCompact_Icc (Set.nonempty_Icc.mpr h₁)
    (fun _ h => ⟨h₀.trans h.1,h.2⟩) (-1) (by
      intro s hs u hu h
      linarith only [below hq hs.1 h hu.1])
  refine ⟨min a c,max b d,lt_min ha hc,hb.trans_le (le_max_left _ _),?_⟩
  intro s hs u hu
  have hp := sub_nonneg.mpr (bottom_le q s hu)
  constructor
  · intro h
    have he := hl s hs u ⟨hu.1,h⟩
    rw [one_mul] at he
    exact (min_le_left a c).trans (he.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left b d) hp) _))
  · intro h
    have he := hr s hs u ⟨h,hu.2⟩
    rw [neg_one_mul] at he
    exact (min_le_right a c).trans (he.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_right b d) hp) _))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
