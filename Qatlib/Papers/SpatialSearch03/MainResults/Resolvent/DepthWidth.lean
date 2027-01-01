/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Infrared
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.BoxSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Momentum partition at the inverse length of the negative state

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ δ : ℝ} {w i : V n d} {r : ℕ}

/-- Width selection also valid when the coupling is small or tends to zero. -/
theorem depth_width (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n d (-δ) = 1) (w : V n d) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧
      (n:ℝ)^2 * δ ≤ max γ δ * (r:ℝ)^2 ∧
      (r:ℝ)^d * lowMass γ w ≤ boxFactor d ^ 2 := by
  let Γ := max γ δ
  have hu : 1 ≤ Γ / δ := (le_div_iff₀ hd).mpr (by rw [one_mul]; exact le_max_right _ _)
  obtain ⟨r,hr,hR,h1,h2⟩ := width_exists (n := n) hu zero_lt_one le_rfl
  rw [mul_one,div_mul_eq_mul_div,le_div_iff₀ hd] at h1
  rw [mul_one,div_mul_eq_mul_div,div_lt_iff₀ hd] at h2
  have hb := box_mass γ w hg hd hf (positiveBox n d r)
    (fun _ hm => energy_in_box γ (le_max_left γ δ) hR h2.le
      (hg.trans_le (le_max_left _ _)).le hm)
  rw [positiveBox_card _ hR,Nat.cast_pow] at hb
  exact ⟨r,hr,hR,h1,hb⟩

theorem outer_pole [NeZero d] (hg : 0 < γ) (hd : 0 < δ)
    (hs : (n:ℝ)^2 * δ ≤ max γ δ * (r:ℝ)^2) {m : V n d} (hm : r < maxNorm n m) :
    δ ≤ γ * energy m := by
  have hn := maxNorm_le_n m
  have h0 : (r:ℝ)^2 < (n:ℝ)^2 := by gcongr;exact hm.trans_le hn
  have hl : δ ≤ γ := by
    by_contra! he
    rw [max_eq_right he.le] at hs
    linarith [mul_lt_mul_of_pos_right h0 hd]
  rw [max_eq_left hl] at hs
  have hu := dispersion_ge_maxNorm_sq (NeZero.pos n) m
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
  have hx : (r:ℝ)^2 ≤ (maxNorm n m : ℝ)^2 := by gcongr
  have he : (r:ℝ)^2 ≤ energy m * (n:ℝ)^2 := hx.trans
    ((le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 16)).trans hu)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn')
  linarith [mul_le_mul_of_nonneg_left he hg.le]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
