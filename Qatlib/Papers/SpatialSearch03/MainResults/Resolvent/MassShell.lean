/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ShellDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounding a full momentum shell by an inverse square

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ} [NeZero n] [NeZero d]

def residue (j : ℕ) (m : V n d) := (energy m)⁻¹ - smooth j (point m)

def skin (n d r : ℕ) [NeZero n] := (rest n d).filter (fun m => maxNorm n m = r)

omit [NeZero d] in
theorem skin_card {r : ℕ} (hr : 0 < r) :
    ((skin n d r).card : ℝ) ≤ (3 * (r:ℝ))^d := by
  have h : skin n d r ⊆ univ.filter (fun m : V n d => maxNorm n m ≤ r) := by
    intro m hm
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2.le⟩
  have hh := (card_le_card h).trans (card_le_box r)
  exact_mod_cast hh.trans (Nat.pow_le_pow_left (by omega : 2*r+1 ≤ 3*r) d)

theorem residue_bound (h : n ≤ 4 * (d+1) * 2^j) {r : ℕ} (hr : 0 < r)
    {m : V n d} (hm : m ∈ skin n d r) :
    residue j m ≤ (shellFactor d / r)^d * ((n:ℝ)^2 / (r:ℝ)^2) := by
  obtain ⟨h0,h1⟩ := mem_filter.mp hm
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have he := inv_dispersion_le (NeZero.pos n) (mem_erase.mp h0).1
  have hx := taper_shell h h0
  rw [h1] at he hx
  have hq := scaled_range (point m)
  rw [residue,smooth_at_point h0,sub_div,one_div,sub_sub_cancel,div_eq_mul_inv]
  refine mul_le_mul (pow_le_pow_left₀ (taper_range j hq.1 hq.2).1
    ((le_div_iff₀ hp).mpr hx) d) ?_ (inv_nonneg.mpr (rest_pos h0).le) (by
      unfold shellFactor;positivity)
  exact he.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by linarith [sq_nonneg (r:ℝ)]))

theorem skin_bound (h : n ≤ 4 * (d+1) * 2^j) {r : ℕ} (hr : 0 < r) :
    ∑ m ∈ skin n d r, residue j m ≤
      (3 * shellFactor d)^d * (n:ℝ)^2 * (1/(r:ℝ)^2) := by
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hu := sum_le_sum (s := skin n d r) fun _ hm => residue_bound h hr hm
  rw [sum_const,nsmul_eq_mul] at hu
  apply hu.trans
  refine (mul_le_mul_of_nonneg_right (skin_card hr) (by unfold shellFactor;positivity)).trans ?_
  rw [← mul_assoc,← mul_pow,mul_assoc (3:ℝ),mul_div_cancel₀ _ hp.ne']
  exact le_of_eq (by ring)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
