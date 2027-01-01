/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Integrability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Decay of the reciprocal error on grid shells

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ} [NeZero n] [NeZero d]

/-- A grid with side at most four times the chosen frequency cutoff. -/
def shellFactor (d : ℕ) : ℝ := 4 * d * ((d : ℝ)+1)^2

theorem scaled_taper_le (j : ℕ) (m : V n d) :
    ((2:ℝ)^j)^2 * energy m * taper j (scaled (point m)) ≤ 4 * d := by
  have a := scaled_range (point m)
  have h := (taper_range j a.1 a.2).2.2
  have he : energy m = 4 * d * scaled (point m) := by
    rw [← band_scaled,band_point,energy]
  rw [he]
  linarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4*d by positivity)]

theorem taper_shell (h : n ≤ 4 * (d+1) * 2^j) {m : V n d} (hm : m ∈ rest n d) :
    taper j (scaled (point m)) * (maxNorm n m : ℝ) ≤ shellFactor d := by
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
  have hu : (n : ℝ) ≤ 4 * ((d:ℝ)+1) * 2^j := by exact_mod_cast h
  apply (mul_le_mul_of_nonneg_left (show r ≤ r^2 by nlinarith) hq).trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16 * ((2:ℝ)^j)^2)
  calc
    _ = ((2:ℝ)^j)^2 * q * (16 * r^2) := by ring
    _ ≤ ((2:ℝ)^j)^2 * q * (energy m * (n:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (((2:ℝ)^j)^2 * energy m * q) * (n:ℝ)^2 := by ring
    _ ≤ 4 * d * (4 * ((d:ℝ)+1) * 2^j)^2 :=
      mul_le_mul (scaled_taper_le j m) (pow_le_pow_left₀ hn.le hu 2) (sq_nonneg _) (by positivity)
    _ = _ := by unfold shellFactor; ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
