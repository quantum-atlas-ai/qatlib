/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Program
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Almost-sure termination from a geometric tail after the high-frequency transition
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.CountRel

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N t c : ℕ}

open Filter Topology

/-- The total mass already stopped plus the remaining reach is always exactly one. -/
theorem partial_mass (U : Preparation N) (F : Fin N → Bool) (i : ℕ) :
    (∑ k ∈ range i, stop U F k) + reach U F i = 1 := by
  induction i with
  | zero => simp [reach]
  | succ i ih =>
    rw [sum_range_succ, reach_next, stop]
    linarith

/-- The late tail is geometric even after conditioning on all previous failures.
There is no finite cap on the number of doublings. -/
theorem late_tail (U : Preparation N) (F : Fin N → Bool)
    (ht : 2 * (sourceMarked F).card ≤ N) {j : ℕ}
    (hh : ∀ i, j ≤ i → 2 ≤ (grid i : ℝ) * phase N (sourceMarked F).card)
    (d : ℕ) : reach U F (j+d) ≤ (1 / 4 : ℝ) ^ d := by
  induction d with
  | zero => rw [Nat.add_zero, pow_zero]; exact (reach_bounds U F j).2
  | succ d ih =>
    rw [← Nat.add_assoc, reach_next, pow_succ]
    have hu : 1 - fire U F (j+d) ≤ 1 / 4 :=
      (late_rate (walsh (j+d+2)) U F (pairs N) (grid_valid (j+d))
        ht (hh _ (by omega))).trans (late_decay N)
    exact mul_le_mul ih hu (sub_nonneg.mpr (fire_bounds U F _).2) (by positivity)

/-- The probability of still running converges to zero for every positive promised count. -/
theorem reach_zero (U : Preparation N) (F : Fin N → Bool)
    (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    Tendsto (reach U F) atTop (𝓝 0) := by
  obtain ⟨j, _, _, hh⟩ := transition hp ht
  rw [← tendsto_add_atTop_iff_nat j]
  exact squeeze_zero (fun i => (reach_bounds U F (i+j)).1)
    (fun i => show reach U F (i+j) ≤ (1/4 : ℝ)^i by
      rw [Nat.add_comm i j]
      exact late_tail U F ht hh i)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- The first-stop distribution is normalized. This is the termination assertion for
the source's unbounded loop on its positive-count domain. -/
theorem termination (U : Preparation N) (F : Fin N → Bool)
    (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    HasSum (stop U F) 1 := by
  have he : (fun i => ∑ k ∈ range i, stop U F k) = fun i => 1 - reach U F i := by
    funext i
    linarith [partial_mass U F i]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => (stop_bounds U F i).1) 1).mpr
  rw [he]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (reach_zero U F hp ht)

end Qatlib.Papers.QCounting98.MainResults.CountRel
