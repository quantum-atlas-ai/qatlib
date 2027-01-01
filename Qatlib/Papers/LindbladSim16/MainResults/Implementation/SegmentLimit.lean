/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SegmentLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A limit criterion stated in terms of total time

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Filter Topology
variable {D m q n : ℕ} {t C a : ℝ}


namespace SegmentParameter

/-- The accumulated logarithmic correction vanishes uniformly for bounded durations. -/
theorem vanishes (L : Lists D m q) {δ : ℕ → ℝ} (ht : ∀ n, 0 ≤ δ n)
    (hb : ∀ᶠ n in atTop, n*δ n ≤ C) :
    Tendsto (fun n : ℕ => Real.log (parameter L n (δ n)) + 2*L.scale*(n*δ n))
      atTop (𝓝 0) := by
  have hz : Tendsto δ atTop (𝓝 0) := by
    have hl : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall ht) ?_
    filter_upwards [hb,eventually_gt_atTop 0] with n hn hn'
    rw [le_div_iff₀ (by positivity : (0:ℝ) < n),mul_comm]
    exact hn
  have hh : Tendsto (fun n => (2*L.scale)^2*C*δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hz.const_mul ((2*L.scale)^2*C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun n => (log_bound L (ht n) n).1) ?_
  filter_upwards [hb] with n hn
  exact (log_bound L (ht n) n).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (sq_nonneg _)) (ht n))

/-- Total simulated time tending to a gives the exact parameter limit. -/
theorem converges (L : Lists D m q) {δ : ℕ → ℝ} (ht : ∀ n, 0 ≤ δ n)
    (ha : Tendsto (fun n : ℕ => n*δ n) atTop (𝓝 a)) :
    Tendsto (fun n => parameter L n (δ n)) atTop (𝓝 (Real.exp (-(2*L.scale*a)))) := by
  have hb := ha.eventually (ge_mem_nhds (show a < a+1 by linarith))
  have h := (vanishes L ht hb).sub (ha.const_mul (2*L.scale))
  have he := h.rexp
  simpa only [add_sub_cancel_right,zero_sub,Real.exp_log (positive L (ht _) _)] using he

/-- If the parameter converges to a positive value, bounded time must converge too,
unless the coefficient scale vanishes. -/
theorem converse (L : Lists D m q) (hs : 0 < L.scale) {δ : ℕ → ℝ} (ht : ∀ n, 0 ≤ δ n)
    (hb : ∀ᶠ n in atTop, n*δ n ≤ C) (ha : 0 < a)
    (h : Tendsto (fun n => parameter L n (δ n)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => n*δ n) atTop (𝓝 (-Real.log a / (2*L.scale))) := by
  have hh := ((vanishes L ht hb).sub (h.log ha.ne')).div_const (2*L.scale)
  simpa only [zero_sub,add_sub_cancel_left,mul_div_cancel_left₀ _ (by positivity :
    2*L.scale ≠ 0)] using hh

end SegmentParameter

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
