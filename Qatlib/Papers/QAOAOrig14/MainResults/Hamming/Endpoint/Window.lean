/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Time assumptions for resolving the individual terminal layers
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

open Filter
open scoped Topology
variable {a : ℝ} {T : ℕ → ℝ}

/-- Sufficient regime for resolving the split. Physical time dominates
n to the power 45 and has zero exponential growth rate. -/
def Window (T : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => T n/(n:ℝ)^45) atTop atTop ∧
    Tendsto (fun n => log (T n)/(n:ℝ)) atTop (𝓝 0)

/-- A power-law lower bound is more than enough for growth. -/
theorem Window.slow (h : Window T) : SlowDuration T := by
  refine ⟨tendsto_atTop_mono' _ ?_ h.1,h.2⟩
  filter_upwards [eventually_ge_atTop 1,h.1.eventually (eventually_gt_atTop 0)]
    with n hn hp
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hi : 1 ≤ (n:ℝ)^45 := one_le_pow₀ hn'
  have hv : 0 < T n := by
    simpa only [zero_mul] using (lt_div_iff₀ (zero_lt_one.trans_le hi)).mp hp
  exact div_le_self hv.le hi

/-- All lower powers are covered by the same duration assumption. -/
theorem Window.power (h : Window T) {k : ℕ} (hk : k ≤ 45) :
    Tendsto (fun n : ℕ => (n:ℝ)^k/T n) atTop (𝓝 0) := by
  have ht := h.slow.1.eventually (eventually_gt_atTop 0)
  have hg : Tendsto (fun n : ℕ => (n:ℝ)^45/T n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp h.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [ht] with n hn
    exact div_nonneg (by positivity) hn.le
  filter_upwards [eventually_ge_atTop 1,ht] with n hn hp
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hn) hk) hp.le

/-- Prefix time cost vanishes even though the cutoff is moving. -/
theorem Window.price_zero (h : Window T) (ha : 0 < a) :
    Tendsto (fun n => price n (stop a n)/((1-stop a n)*T n)) atTop (𝓝 0) := by
  have hp := ((h.power (show 29 ≤ 45 by omega)).const_mul (1792/a^2)).add
    ((h.power (le_refl 45)).const_mul (1204224/a^3))
  have hd := (stop_zero a).const_sub 1
  have he := hp.div hd (by norm_num)
  simp only [mul_zero,add_zero,zero_div] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [price_formula hn ha]
  simp only [Pi.div_apply,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
