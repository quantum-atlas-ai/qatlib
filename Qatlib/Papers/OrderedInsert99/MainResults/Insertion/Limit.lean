/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Insertion.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence at every gap count and a numerical upper bound
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Insertion

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k j : ℕ}


open Filter Topology
open Real (logb)

/-- All integer gap counts tend to the stated rate, including sizes strictly
between successive powers of 52. -/
theorem limit :
    Tendsto (fun n : ℕ => (cost n:ℝ) / logb 2 n) atTop (𝓝 rate) := by
  have hg : Tendsto (fun n : ℕ => logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => rate + 3 / logb 2 (n:ℝ)) atTop (𝓝 rate) := by
    simpa using (tendsto_const_nhds (x := rate)).add
      (tendsto_const_nhds.div_atTop hg : Tendsto (fun n : ℕ => (3:ℝ) / logb 2 n) _ (𝓝 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hg.eventually (eventually_gt_atTop 0)]
      with n hn hl
    exact (le_div_iff₀ hl).mpr (rounding hn).1
  · filter_upwards [eventually_ge_atTop 1, hg.eventually (eventually_gt_atTop 0)]
      with n hn hl
    apply (div_le_iff₀ hl).mpr
    change (cost n:ℝ) ≤ (rate + 3 / logb 2 n)*logb 2 n
    rw [add_mul, div_mul_cancel₀ _ hl.ne']
    exact (rounding hn).2.le

theorem eventually_lt :
    ∀ᶠ n : ℕ in atTop, (cost n:ℝ) < 53/100 * logb 2 n := by
  filter_upwards [eventually_gt_atTop 1, limit.eventually (gt_mem_nhds rate_lt)] with n hn hl
  have h : 0 < logb 2 (n:ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
  exact (div_lt_iff₀ h).mp hl

end Qatlib.Papers.OrderedInsert99.MainResults.Insertion
