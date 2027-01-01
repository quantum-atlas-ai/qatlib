/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stationary points of the cubic potential and uniqueness in each phase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

/-- A derivative vanishes between two equal function values on an
interior segment of the physical weight coordinate. -/
theorem between_equal {f g : ℝ → ℝ}
    (hd : ∀ {u}, u ∈ Set.Ioo (0:ℝ) 1 → HasDerivAt f (g u) u)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ Set.Ioo (0:ℝ) 1) (huv : u < v)
    (he : f u = f v) : ∃ t ∈ Set.Ioo u v, t ∈ Set.Ioo (0:ℝ) 1 ∧ g t = 0 := by
  have sub : Set.Icc u v ⊆ Set.Ioo (0:ℝ) 1 :=
    fun _ ht => ⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩
  have hf : ContinuousOn f (Set.Icc u v) := fun _ h => (hd (sub h)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_zero huv hf he
    (f' := g) (fun _ h => hd (sub (Set.Ioo_subset_Icc_self h)))
  exact ⟨t,ht,sub (Set.Ioo_subset_Icc_self ht),h⟩

/-- Three stationary points force a zero of the third derivative
strictly between the outer two. -/
theorem third_zero {a b c : ℝ} (q : ℕ) (s : ℝ)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (hab : a < b) (hbc : b < c)
    (h₁ : V₁ q s a = 0) (h₂ : V₁ q s b = 0) (h₃ : V₁ q s c = 0) :
    ∃ u ∈ Set.Ioo a c, V₃ q s u = 0 := by
  obtain ⟨u,hu,hu',he⟩ := between_equal (V₂_eq q s) ha hb hab (h₁.trans h₂.symm)
  obtain ⟨v,hv,hv',hf⟩ := between_equal (V₂_eq q s) hb hc hbc (h₂.trans h₃.symm)
  obtain ⟨w,hw,_,hg⟩ := between_equal (V₃_eq q s) hu' hv' (hu.2.trans hv.1)
    (he.trans hf.symm)
  exact ⟨w,⟨hu.1.trans hw.1,hw.2.trans hv.2⟩,hg⟩

/-- There cannot be four distinct stationary points at an interior
parameter. -/
theorem no_four {a b c d : ℝ} (q : ℕ) (hs : s < 1)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hc : c ∈ Set.Ioo (0:ℝ) 1) (hd : d ∈ Set.Ioo (0:ℝ) 1)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h₁ : V₁ q s a = 0) (h₂ : V₁ q s b = 0) (h₃ : V₁ q s c = 0)
    (h₄ : V₁ q s d = 0) : False := by
  obtain ⟨u,hu,hu',he⟩ := between_equal (V₂_eq q s) ha hb hab (h₁.trans h₂.symm)
  obtain ⟨v,hv,hv',hf⟩ := between_equal (V₂_eq q s) hb hc hbc (h₂.trans h₃.symm)
  obtain ⟨w,hw,hw',hg⟩ := between_equal (V₂_eq q s) hc hd hcd (h₃.trans h₄.symm)
  obtain ⟨x,hx,hx',hi⟩ := between_equal (V₃_eq q s) hu' hv' (hu.2.trans hv.1)
    (he.trans hf.symm)
  obtain ⟨y,hy,hy',hj⟩ := between_equal (V₃_eq q s) hv' hw' (hv.2.trans hw.1)
    (hf.trans hg.symm)
  have hm := third_mono hx' hy' (hx.2.trans hy.1)
  unfold V₃ at hi hj
  linarith only [hi,hj,mul_lt_mul_of_pos_left hm (sub_pos.mpr hs)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
