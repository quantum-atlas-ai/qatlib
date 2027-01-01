/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Minimum
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Weight
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# One-layer concentration near the minimizing string

The uniform first-moment bound controls the entire upper tail of the
output weight. This proves concentration on a vanishing fraction of
the n bits and allows even slowly diverging absolute thresholds.
It makes no assertion of unit mass on the exact minimizing string.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming

open Real Filter Topology
open Qatlib.Papers.AdiabVsAnn02.MainResults (hammingWeight)
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

/-- Probability of observing at least t ones after the chosen layer. -/
def tail (n : ℕ) (t : ℝ) :=
  ∑ x : Fin n → Bool with t ≤ (hammingWeight x : ℝ), output n x

/-- This is the upper tail of a normalized probability law. -/
theorem output_total (n : ℕ) : ∑ x, output n x = 1 := probability_total _ _ _

/-- The Born measurement gives nonnegative mass to any upper tail. -/
theorem tail_nonneg (n : ℕ) (t : ℝ) : 0 ≤ tail n t :=
  Finset.sum_nonneg fun _ _ => probability_nonneg _ _ _ _

/-- Finite-size concentration bound for the unscaled cost of [3]. -/
theorem tail_bound {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) :
    tail n t ≤ (169 * π^2 / 16) / t := by
  apply (le_div_iff₀ ht).mpr
  unfold tail
  rw [Finset.sum_mul]
  apply le_trans _ (expected_weight hn)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun x : Fin n → Bool => t ≤ (hammingWeight x : ℝ)) Finset.univ)
    (fun x _ _ => mul_nonneg (probability_nonneg _ _ _ _) (by positivity)))
  exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (Finset.mem_filter.mp hx).2 (probability_nonneg _ _ _ _)

/-- The mass outside any growing Hamming ball tends to zero. -/
theorem concentration {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => tail n (r n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 169 * π^2 / 16)).div_atTop hr)
    (Eventually.of_forall fun n => tail_nonneg n (r n)) ?_
  filter_upwards [eventually_ge_atTop 3,hr.eventually (eventually_gt_atTop 0)] with n hn ht
  exact tail_bound hn ht

/-- The measured fraction of ones tends to the minimizing value zero
in probability as n grows, through either parity. -/
theorem near_minimum {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => tail n (ε * n)) atTop (𝓝 0) :=
  concentration (tendsto_natCast_atTop_atTop.const_mul_atTop hε)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming
