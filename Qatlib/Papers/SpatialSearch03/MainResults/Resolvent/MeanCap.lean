/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Means
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Regimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounding all regularized means without an integrability assumption

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ} [NeZero n]

theorem smooth_at_point [NeZero d] {m : V n d} (hm : m ∈ rest n d) (j : ℕ) :
    smooth j (point m) = (1 - taper j (scaled (point m)) ^ d) / energy m := by
  have h : 0 < band (point m) := by rw [band_point];exact rest_pos hm
  rw [smooth_error j h,band_point,energy]

theorem smooth_le_inv [NeZero d] {m : V n d} (hm : m ∈ rest n d) (j : ℕ) :
    smooth j (point m) ≤ (energy m)⁻¹ := by
  have h := scaled_range (point m)
  rw [smooth_at_point hm,← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg (taper_range j h.1 h.2).1 _))
    (rest_pos hm).le

theorem approxMean_split (h : 2^j * (d+1) < n) :
    (n : ℝ)^d * approxMean d j =
      smooth j (point (0 : V n d)) + ∑ m ∈ rest n d, smooth j (point m) := by
  rw [approxMean_exact h,mul_inv_cancel_left₀ (volume_pos n d).ne',
    ← add_sum_erase _ _ (mem_univ 0),rest]

theorem approxMean_upper [NeZero d] (h : 2^j * (d+1) < n) :
    (n : ℝ)^d * (approxMean d j - latSum1 n d) ≤ (n : ℝ)^2 := by
  have hk : 2^j ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos d)).trans h.le
  have hp : ((2:ℝ)^j)^2 ≤ (n : ℝ)^2 := by gcongr;exact_mod_cast hk
  have hh := sum_le_sum (s := rest n d) fun _ hm => smooth_le_inv hm j
  rw [mean_sum] at hh
  rw [mul_sub,approxMean_split h]
  linarith [(smooth_cap j (point (0 : V n d))).trans hp]

theorem approxMean_bound (hd : 3 ≤ d) (j : ℕ) :
    approxMean d j ≤ 1 + (3 ^ (d+1) + 1) / 16 := by
  have : NeZero d := ⟨by omega⟩
  let m := 2^j * (d+1) + 1
  have hm : 0 < m := Nat.succ_pos _
  have : NeZero m := ⟨hm.ne'⟩
  have hr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have h := (approxMean_upper (j := j) (d := d) (n := m) (Nat.lt_succ_self _)).trans
    (pow_le_pow_right₀ hr (show 2 ≤ d by omega))
  have hh := le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) (volume_pos m d)
  linarith [latSum1_le hm hd]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
