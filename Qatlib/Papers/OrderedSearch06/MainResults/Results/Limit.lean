/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Results.Finite
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The logarithmic limit and the half-logarithm benchmark for actual comparison counts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Results

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Concepts.OrderedOracle.TiSdpBridge Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {n : ℕ}
open Recursion
open Real (logb)

open Filter Topology

/-- The exact integer count has the advertised leading constant over
all positive sizes, including sizes between successive powers of 605. -/
theorem limit :
    Tendsto (fun n : ℕ => (charged n:ℝ) / logb 2 n) atTop (𝓝 coefficient) := by
  have hg : Tendsto (fun n : ℕ => logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => coefficient + 4 / logb 2 (n:ℝ)) atTop (𝓝 coefficient) := by
    simpa using (tendsto_const_nhds (x := coefficient)).add
      (tendsto_const_nhds.div_atTop hg : Tendsto (fun n : ℕ => (4:ℝ) / logb 2 n) _ (𝓝 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 1,hg.eventually (eventually_gt_atTop 0)] with n hn hl
    exact (le_div_iff₀ hl).mpr (rounding (by decide : 1 < 605) 4 hn).1
  · filter_upwards [eventually_ge_atTop 1,hg.eventually (eventually_gt_atTop 0)] with n hn hl
    apply (div_le_iff₀ hl).mpr
    change (charged n:ℝ) ≤ (coefficient + 4/logb 2 n)*logb 2 n
    rw [add_mul,div_mul_cancel₀ _ hl.ne']
    have h := (rounding (by decide : 1 < 605) 4 hn).2
    push_cast at h
    exact h

/-- The actual comparison budget eventually beats half the base-two
logarithm, with the ceiling cost already charged. -/
theorem half :
    ∀ᶠ n : ℕ in atTop, (charged n:ℝ) < logb 2 n / 2 := by
  filter_upwards [eventually_gt_atTop 1,limit.eventually (gt_mem_nhds improvement.2)] with n hn hl
  have hp : 0 < logb 2 (n:ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
  linarith only [(div_lt_iff₀ hp).mp hl]

end Qatlib.Papers.OrderedSearch06.MainResults.Results
