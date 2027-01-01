/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerMoment
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SecondError
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Marginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A uniform bound for the error in a positive inverse moment

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

variable {j : ℕ} [NeZero n] [NeZero d]

/-- The angular cutoff grows with the order so the Fourier polynomial
will fit the grid even after taking the pth power. -/
def powerFactor (d p : ℕ) : ℝ := 4*d*((d:ℝ)*p+1)^2

/-- An upper bound on the product of the taper and the shell radius. -/
theorem power_taper (h : n ≤ cutoff (d*p) j) {m : V n d} (hm : m ∈ rest n d) :
    taper j (scaled (point m)) * (maxNorm n m : ℝ) ≤ powerFactor d p := by
  let q := taper j (scaled (point m))
  let r := (maxNorm n m : ℝ)
  have hx := scaled_range (point m)
  have hq : 0 ≤ q := (taper_range j hx.1 hx.2).1
  have hr : 1 ≤ r := by
    unfold r
    exact_mod_cast maxNorm_pos_of_ne_zero (mem_erase.mp hm).1
  have hn := (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n : ℝ))
  have hl : 16 * r^2 ≤ energy m * (n : ℝ)^2 := by
    have hh := dispersion_ge_maxNorm_sq (NeZero.pos n) m
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
    exact hh
  have hu : (n : ℝ) ≤ 4 * ((d:ℝ)*p+1) * 2^j := by unfold cutoff at h;exact_mod_cast h
  apply (mul_le_mul_of_nonneg_left (show r ≤ r^2 by nlinarith) hq).trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16 * ((2:ℝ)^j)^2)
  calc
    _ = ((2:ℝ)^j)^2 * q * (16 * r^2) := by ring
    _ ≤ ((2:ℝ)^j)^2 * q * (energy m * (n:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (((2:ℝ)^j)^2 * energy m * q) * (n:ℝ)^2 := by ring
    _ ≤ 4 * d * (4 * ((d:ℝ)*p+1) * 2^j)^2 :=
      mul_le_mul (scaled_taper_le j m) (pow_le_pow_left₀ hn.le hu 2) (sq_nonneg _) (by positivity)
    _ = _ := by unfold powerFactor; ring

/-- Relative truncation error for a nonzero mode, obtained before estimating
the size of its inverse energy. -/
theorem power_difference {m : V n d} (hm : m ∈ rest n d) (j p : ℕ) :
    (energy m)⁻¹ ^ p - smooth j (point m)^p ≤
      p * taper j (scaled (point m))^d * ((energy m)⁻¹)^p := by
  let q := taper j (scaled (point m))^d
  obtain ⟨hx,hy⟩ := scaled_range (point m)
  obtain ⟨hl,hu,_⟩ := taper_range j hx hy
  have hq : 0 ≤ q := pow_nonneg hl _
  have h1 : q ≤ 1 := pow_le_one₀ hl hu
  have hd := powers_difference zero_le_one le_rfl (sub_nonneg.mpr h1)
    (sub_le_self 1 hq) p
  rw [one_pow,sub_sub_cancel,abs_of_nonneg hq] at hd
  rw [smooth_at_point hm,div_eq_mul_inv,mul_pow]
  have he := (rest_pos hm).le
  exact le_trans (le_of_eq (by ring : (energy m)⁻¹ ^ p - (1-q)^p * (energy m)⁻¹ ^ p =
      (1-(1-q)^p) * (energy m)⁻¹ ^ p))
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd) (by positivity))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
