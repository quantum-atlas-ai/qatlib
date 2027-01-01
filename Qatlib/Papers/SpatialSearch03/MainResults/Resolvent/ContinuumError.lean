/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.MeanTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite-volume first moment differs from the continuum value by O(n²⁻ᵈ)

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ} [NeZero n]

omit [NeZero n] in
theorem choose_cutoff (h : d+1 < n) :
    ∃ j : ℕ, 2^j * (d+1) < n ∧ n ≤ cutoff d j := by
  have hp : ∃ j : ℕ, n ≤ 2 * (d+1) * 2^j :=
    ⟨n,(Nat.lt_two_pow_self (n := n)).le.trans (Nat.le_mul_of_pos_left _ (by positivity))⟩
  let j := Nat.find hp
  have hh : n ≤ 2 * (d+1) * 2^j := Nat.find_spec hp
  refine ⟨j,?_,hh.trans (by unfold cutoff;gcongr;norm_num)⟩
  by_cases hj : j = 0
  · simpa [hj] using h
  have hs := lt_of_not_ge (Nat.find_min hp (show j-1 < j by
    exact Nat.sub_lt (Nat.pos_of_ne_zero hj) one_pos))
  rw [show 2^j * (d+1) = 2 * (d+1) * 2^(j-1) by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj),pow_succ]
    ring]
  exact hs

/-- Quantitative finite-volume correction at every dimension d≥3. The constant
is explicit and is independent of the coupling and of the side length. -/
theorem first_moment_error (hd : 3 ≤ d) (hn : d+1 < n) :
    (n : ℝ)^(d-2) * |latSum1 n d - continuum d| ≤ 3 * budget d := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨i,h,hu⟩ := choose_cutoff hn
  have hh : (n:ℝ)^(d-2) ≤ (cutoff d i : ℝ)^(d-2) := by gcongr
  have hp : 0 ≤ (n : ℝ)^(d-2) := by positivity
  have ha := (mul_le_mul_of_nonneg_right hh
    (sub_nonneg.mpr (mean_le hd i))).trans (mean_tail hd i)
  have hb := grid_error_upper (show 2 ≤ d by omega) h
  have hc := grid_error_lower (show 2 ≤ d by omega) h hu
  have hf := mul_le_mul_of_nonneg_left (mean_le hd i) hp
  rw [← abs_of_nonneg hp,← abs_mul,abs_le]
  constructor
  · linarith [budget_ge d]
  · have hd' : shellBudget d ≤ budget d := by unfold budget;linarith
    linarith [budget_ge d]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
