/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Results.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Leading term for the insertion sort after Eq. (40)

The comparison count refers to the padded four-query procedure on 605
positions. It includes rounding at every insertion and is independent
of the values and multiplicities of the keys.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Results

open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Concepts.OrderedOracle
open Real (logb)
open Filter Topology

variable {α : Type*} [LinearOrder α]

/-- For any nonempty list the charged cost differs from the continuous
sorting expression by at most one comparison per key below or four above. -/
theorem sorting_bounds (xs : List α) (hn : 0 < xs.length) :
    let n := (xs.length : ℝ)
    let q := ((sortWithSearch base xs).2 : ℝ)
    coefficient * (n * logb 2 n) - n ≤ q ∧ q ≤ coefficient * (n * logb 2 n) + 4 * n := by
  obtain ⟨_, _, _, _, hl, hu⟩ := sorting xs
  have hc : 0 ≤ coefficient := by linarith only [decimal.1]
  have hp : (0 : ℝ) < xs.length := by exact_mod_cast hn
  have hf : (0 : ℝ) < xs.length.factorial := by exact_mod_cast Nat.factorial_pos _
  have hm : (xs.length.factorial : ℝ) ≤ (xs.length : ℝ) ^ xs.length := by
    exact_mod_cast Nat.factorial_le_pow xs.length
  have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num) hf hm
  rw [Real.logb_pow] at hh
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_left (Insertion.factorial_lower hn) hc,
      mul_le_mul_of_nonneg_right improvement.2.le hp.le]
  · exact hu.trans (add_le_add_left (mul_le_mul_of_nonneg_left hh hc) _)

/-- For every family of lists whose length tends to infinity, the ratio of
actual comparisons to the length times its binary logarithm tends to the
same constant as for ordered search. -/
theorem sorting_limit (xs : ℕ → List α)
    (hx : Tendsto (fun i => (xs i).length) atTop atTop) :
    Tendsto (fun i => ((sortWithSearch base (xs i)).2 : ℝ) /
      ((xs i).length * logb 2 (xs i).length)) atTop (𝓝 coefficient) := by
  have hg : Tendsto (fun i => logb 2 ((xs i).length : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp hx)
  have hl : Tendsto (fun i => coefficient - 1 / logb 2 (xs i).length) atTop (𝓝 coefficient) := by
    simpa using (tendsto_const_nhds (x := coefficient)).sub
      (tendsto_const_nhds.div_atTop hg : Tendsto (fun i => (1 : ℝ) / logb 2 (xs i).length) _ (𝓝 0))
  have hu : Tendsto (fun i => coefficient + 4 / logb 2 (xs i).length) atTop (𝓝 coefficient) := by
    simpa using (tendsto_const_nhds (x := coefficient)).add
      (tendsto_const_nhds.div_atTop hg : Tendsto (fun i => (4 : ℝ) / logb 2 (xs i).length) _ (𝓝 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hx.eventually (eventually_gt_atTop 0),
        hg.eventually (eventually_gt_atTop 0)] with i hn hp
    have hn' : (0 : ℝ) < (xs i).length := by exact_mod_cast hn
    apply (le_div_iff₀ (mul_pos hn' hp)).mpr
    rw [sub_mul, mul_comm ((xs i).length : ℝ), ← mul_assoc (1 / _), div_mul_cancel₀ _ hp.ne',
      one_mul, mul_comm (logb 2 _)]
    exact (sorting_bounds (xs i) hn).1
  · filter_upwards [hx.eventually (eventually_gt_atTop 0),
        hg.eventually (eventually_gt_atTop 0)] with i hn hp
    have hn' : (0 : ℝ) < (xs i).length := by exact_mod_cast hn
    apply (div_le_iff₀ (mul_pos hn' hp)).mpr
    rw [add_mul, mul_comm ((xs i).length : ℝ), ← mul_assoc (4 / _), div_mul_cancel₀ _ hp.ne',
      mul_comm (logb 2 _)]
    exact (sorting_bounds (xs i) hn).2

end Qatlib.Papers.OrderedSearch06.MainResults.Results
