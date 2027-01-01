/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Regularized reciprocal energy on the torus

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}

/-- Bounded, nonnegative approximation whose averages can be computed exactly. -/
def smooth (j : ℕ) (z : Torus d) := regular d j (scaled z)

theorem smooth_nonneg (j : ℕ) (z : Torus d) : 0 ≤ smooth j z := by
  obtain ⟨h0,h1⟩ := scaled_range z
  have h := (taper_range j h0 h1).1
  exact mul_nonneg (by positivity : 0 ≤ (4*(d:ℝ))⁻¹)
    (mul_nonneg (quotient_bounds j h0 h1).1 (sum_nonneg fun _ _ => by positivity))

theorem smooth_cap [NeZero d] (j : ℕ) (z : Torus d) : smooth j z ≤ ((2:ℝ)^j)^2 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  obtain ⟨h0,h1⟩ := scaled_range z
  have h := taper_range j h0 h1
  have hh : ∑ i ∈ range d, taper j (scaled z) ^ i ≤ (d : ℝ) := by
    have hx : ∑ i ∈ range d, taper j (scaled z) ^ i ≤ ∑ _i ∈ range d, (1:ℝ) :=
      sum_le_sum fun _ _ => pow_le_one₀ h.1 h.2.1
    simpa using hx
  unfold smooth regular
  rw [← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  have hp := (quotient_bounds j h0 h1).1
  refine (mul_le_mul_of_nonneg_left hh hp).trans ?_
  exact mul_le_mul (quotient_bounds j h0 h1).2 (by linarith) hd.le (sq_nonneg _)

theorem smooth_error [NeZero d] (j : ℕ) {z : Torus d} (hz : 0 < band z) :
    smooth j z = (1 - taper j (scaled z)^d) / band z := by
  rw [eq_div_iff hz.ne',mul_comm,← regular_identity d j,← band_scaled]
  rfl

theorem smooth_mono [NeZero d] {z : Torus d} (hz : 0 < band z) :
    Monotone (fun j => smooth j z) := by
  intro i j hij
  obtain ⟨h0,h1⟩ := scaled_range z
  change smooth i z ≤ smooth j z
  rw [smooth_error i hz,smooth_error j hz]
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (pow_le_pow_left₀ (taper_range j h0 h1).1 (taper_decreases h0 h1 hij) _) _) hz.le

theorem smooth_limit [NeZero d] {z : Torus d} (hz : 0 < band z) :
    Tendsto (fun j => smooth j z) atTop (𝓝 (band z)⁻¹) := by
  simp_rw [smooth_error _ hz]
  have ht := (taper_limit (scaled_of_pos hz) (scaled_range z).2).pow d
  simpa only [zero_pow (NeZero.ne d),sub_zero,one_div] using
    ((tendsto_const_nhds (x := (1:ℝ))).sub ht).div_const (band z)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
