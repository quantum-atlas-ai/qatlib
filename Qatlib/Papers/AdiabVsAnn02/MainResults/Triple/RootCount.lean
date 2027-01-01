/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Derivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A line can support the scalar energy at at most two different wells
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

/-- The third kinetic derivative is strictly increasing throughout. -/
theorem third_mono : StrictMonoOn third (Set.Ioo (0:ℝ) 1) := by
  intro u hu v hv huv
  have hu' := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hv' := mul_pos hv.1 (sub_pos.mpr hv.2)
  have ha := Real.sqrt_pos.mpr hu'
  have hb := Real.sqrt_pos.mpr hv'
  rw [third,third,div_lt_div_iff₀ (by positivity) (by positivity)]
  have hp : 3*(2*u-1) < 3*(2*v-1) := by linarith only [huv]
  rcases le_total (u+v) 1 with h|h
  · have h₀ : u*(1-u) ≤ v*(1-v) := by
      linarith only [mul_nonneg (sub_nonneg.mpr huv.le) (sub_nonneg.mpr h)]
    have he := pow_le_pow_left₀ ha.le (sqrt_le_sqrt h₀) 5
    exact (mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left he (by norm_num))
      (by linarith only [h,huv])).trans_lt (mul_lt_mul_of_pos_right hp (by positivity))
  · have h₀ : v*(1-v) ≤ u*(1-u) := by
      linarith only [mul_nonneg (sub_nonneg.mpr huv.le) (sub_nonneg.mpr h)]
    have he := pow_le_pow_left₀ hb.le (sqrt_le_sqrt h₀) 5
    exact (mul_lt_mul_of_pos_right hp (by positivity)).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num))
        (by linarith only [h,huv]))

private theorem between {f g : ℝ → ℝ}
    (hd : ∀ {u}, u ∈ Set.Ioo (0:ℝ) 1 → HasDerivAt f (g u) u)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ Set.Ioo (0:ℝ) 1) (huv : u < v)
    (he : f u = f v) : ∃ t ∈ Set.Ioo u v, t ∈ Set.Ioo (0:ℝ) 1 ∧ g t = 0 := by
  have sub : Set.Icc u v ⊆ Set.Ioo (0:ℝ) 1 :=
    fun _ ht => ⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩
  have hf : ContinuousOn f (Set.Icc u v) := fun _ h => (hd (sub h)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_zero huv hf he
    (f' := g) (fun _ h => hd (sub (Set.Ioo_subset_Icc_self h)))
  exact ⟨t,ht,sub (Set.Ioo_subset_Icc_self ht),h⟩

private theorem three_roots {a b c : ℝ} (q : ℕ) (hs : s < 1)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (hab : a < b) (hbc : b < c)
    (h₁ : V₂ q s a = 0) (h₂ : V₂ q s b = 0) (h₃ : V₂ q s c = 0) : False := by
  obtain ⟨u,hu,hu',he⟩ := between (V₃_eq q s) ha hb hab (h₁.trans h₂.symm)
  obtain ⟨v,hv,hv',hf⟩ := between (V₃_eq q s) hb hc hbc (h₂.trans h₃.symm)
  have hm := third_mono hu' hv' (hu.2.trans hv.1)
  unfold V₃ at he hf
  linarith only [he,hf,mul_lt_mul_of_pos_left hm (sub_pos.mpr hs)]

/-- Three distinct global minima would force at least four zeros
of the first derivative, contrary to strict increase of the third. -/
theorem no_three {w : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hu : Best q s u) (hv : Best q s v) (hw : Best q s w) (h₁ : u < v) (h₂ : v < w) :
    False := by
  have ha := inner hs hu
  have hb := inner hs hv
  have hc := inner hs hw
  have h₃ : V₁ q s u = 0 := stationary ha hu
  have h₄ : V₁ q s v = 0 := stationary hb hv
  have h₅ : V₁ q s w = 0 := stationary hc hw
  obtain ⟨t,ht,ht',he⟩ := between (V₁_eq q s) ha hb h₁ (hu.value.symm.trans hv.value)
  obtain ⟨a,ha₁,ha₂,ha₃⟩ := between (V₂_eq q s) ha ht' ht.1 (h₃.trans he.symm)
  obtain ⟨b,hb₁,hb₂,hb₃⟩ := between (V₂_eq q s) ht' hb ht.2 (he.trans h₄.symm)
  obtain ⟨c,hc₁,hc₂,hc₃⟩ := between (V₂_eq q s) hb hc h₂ (h₄.trans h₅.symm)
  exact three_roots q hs.2 ha₂ hb₂ hc₂ (ha₁.2.trans hb₁.1) (hb₁.2.trans hc₁.1) ha₃ hb₃ hc₃

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
