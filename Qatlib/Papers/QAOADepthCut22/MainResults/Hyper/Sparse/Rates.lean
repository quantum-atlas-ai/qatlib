/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Coupled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The cost of fixing three Poisson counts preserves a small failure rate

The degree is fixed before sending the number of sites to infinity.
Constants need not be uniform in that degree or the grid size.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Filter Topology Real

/-- Exponential failure at fixed degree. -/
def rare (C : ℝ) (n : ℕ) := C * exp (-((n:ℝ)/C))

/-- Positive tolerance per input test at every fixed grid size. -/
theorem tolerance_pos (L : ℕ) : 0 < tolerance L := by unfold tolerance; positivity

/-- The volume term in the exact-count probability charge. -/
theorem penalty_bound {n M d : ℕ} (hn : 0 < n) (hm : M ≤ d*n) {C : ℝ} (hc : 0 < C) :
    2 * penalty M ^ 3 * rare C n ≤
      (2 * (exp 1 * ((d:ℝ)+1) * C)^3 * C) * (((n:ℝ)/C)^3 * exp (-((n:ℝ)/C))) := by
  have ht : (M:ℝ) + 1 ≤ ((d:ℝ)+1) * n := by
    have hm' : (M:ℝ) ≤ d*(n:ℝ) := by exact_mod_cast hm
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hm',hn']
  unfold penalty rare
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht (exp_pos 1).le) 3)
      (by norm_num)) (by positivity)).trans_eq ?_
  field_simp

/-- For a fixed grid the tolerance is eventually met, uniformly for
all clause counts bounded by d times the number of sites. -/
theorem affordable (L d : ℕ) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ M ≤ d*n, 2 * penalty M ^ 3 * rare C n ≤ tolerance L := by
  let B := 2 * (exp 1 * ((d:ℝ)+1) * C)^3 * C
  have h : Tendsto (fun n : ℕ => B * (((n:ℝ)/C)^3 * exp (-((n:ℝ)/C))))
      atTop (𝓝 0) := by
    have h' : Tendsto (fun n : ℕ => (n:ℝ)/C) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const hc
    simpa only [Function.comp_def,mul_zero] using
      (tendsto_const_nhds (x := B)).mul ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp h')
  filter_upwards [eventually_gt_atTop (0:ℕ),h.eventually (Iio_mem_nhds (tolerance_pos L))]
    with n hn hlt M hm
  exact (penalty_bound hn hm hc).trans hlt.le

/-- Linear subsequences of graph sizes diverge. -/
theorem grows {s : ℕ} (hs : 0 < s) : Tendsto (fun n : ℕ => s*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hs) tendsto_id

/-- A positive real multiple of any such size also diverges. -/
theorem grows_real {s : ℕ} (hs : 0 < s) {C : ℝ} (hc : 0 < C) :
    Tendsto (fun n : ℕ => C * (↑(s*n:ℕ):ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp (grows hs)).const_mul_atTop hc

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
