/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Normalized error and selection of the Carleman truncation order

The normalization step in the proof of [LiAn2026], Theorem 4.1,
converts an absolute truncation error into a Euclidean error between
unit vectors. A fixed positive lower bound on the exact lifted norm
allows one truncation threshold for all outputs with that lower bound.
This module treats vector error and eventual truncation orders.

[arXiv:2608.25822v1](https://arxiv.org/abs/2608.25822v1)
-/

@[expose] public section

namespace Qatlib.Papers.FastForwardLi26.CarlemanEmbed.NormalizedError

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distance between the normalizations of two nonzero vectors is at most
twice their absolute error divided by the norm of the reference vector. -/
theorem normalized_sub_norm_le (v y : E) (hv : v ≠ 0) (hy : y ≠ 0) :
    ‖‖y‖⁻¹ • y - ‖v‖⁻¹ • v‖ ≤ 2 * ‖y - v‖ / ‖v‖ := by
  have hvp := norm_pos_iff.mpr hv
  have hyp := norm_pos_iff.mpr hy
  have hsplit : ‖y‖⁻¹ • y - ‖v‖⁻¹ • v =
      (‖y‖⁻¹ - ‖v‖⁻¹) • y + ‖v‖⁻¹ • (y - v) := by
    rw [sub_smul, smul_sub]
    abel
  have hr : ‖y‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖y‖) / (‖y‖ * ‖v‖) := by
    field_simp
  have hfirst : ‖(‖y‖⁻¹ - ‖v‖⁻¹) • y‖ = |‖v‖ - ‖y‖| / ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, hr, abs_div, abs_of_pos (mul_pos hyp hvp)]
    field_simp
  have hsecond : ‖‖v‖⁻¹ • (y - v)‖ = ‖y - v‖ / ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvp.le), div_eq_mul_inv,
      mul_comm]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [hfirst, hsecond, ← add_div, two_mul]
  have hreverse : |‖v‖ - ‖y‖| ≤ ‖y - v‖ := by
    simpa only [norm_sub_rev v y] using abs_norm_sub_norm_le v y
  exact div_le_div_of_nonneg_right (add_le_add hreverse (le_refl _)) hvp.le

/-- For any fixed weak-nonlinearity ratio and positive lower bound on the
reference norm, every sufficiently large truncation order attains the target
normalized vector tolerance, uniformly over vectors obeying the Carleman error
bound. The result gives existence of a threshold, with no oracle cost model. -/
theorem exists_uniform_normalized_truncation_order {R m ε : ℝ}
    (hR : 0 < R) (hR' : R < 1) (hm : 0 < m) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ (v y : E),
      m ≤ ‖v‖ →
      ‖y - v‖ ≤ 2 * (N : ℝ) * R / (1 - R) * (2 * R / (1 + R)) ^ N →
      y ≠ 0 → ‖‖y‖⁻¹ • y - ‖v‖⁻¹ • v‖ ≤ ε := by
  let q := 2 * R / (1 + R)
  have hqpos : 0 ≤ q := by dsimp [q]; positivity
  have hq : q < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  let C := 2 * R / (1 - R)
  have hlimit : Tendsto (fun N : ℕ => C * ((N : ℝ) ^ 1 * q ^ N)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_const_mul_const_pow_of_lt_one 1 hqpos hq)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlimit.eventually (gt_mem_nhds
    (show 0 < m * ε / 2 by positivity)))
  refine ⟨max 1 N₀, le_max_left _ _, ?_⟩
  intro N hN v y hv hy hy0
  have hvp : 0 < ‖v‖ := hm.trans_le hv
  have hrate : 2 * (N : ℝ) * R / (1 - R) * q ^ N < m * ε / 2 := by
    have h := hN₀ N ((le_max_right _ _).trans hN)
    change C * ((N : ℝ) ^ 1 * q ^ N) < m * ε / 2 at h
    convert h using 1
    simp only [C, pow_one, div_eq_mul_inv]
    ring
  refine (normalized_sub_norm_le v y (norm_pos_iff.mp hvp) hy0).trans ?_
  apply (div_le_iff₀ hvp).mpr
  have hprod := mul_le_mul_of_nonneg_left hv hε.le
  change ‖y - v‖ ≤ 2 * (N : ℝ) * R / (1 - R) * q ^ N at hy
  linarith

end Qatlib.Papers.FastForwardLi26.CarlemanEmbed.NormalizedError
