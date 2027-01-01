/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Input
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Concentration near the input at positive short times

A deterministic inequality compares any measurement event on
two kets. Applying it to the uniform input transfers its weight
concentration to the state at the end of the interpolation.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow

open Adiabatic Filter Topology

variable {n : ℕ}

private theorem pointwise (x y : ℂ) : ‖x‖^2 ≤ 2*‖x-y‖^2 + 2*‖y‖^2 := by
  have h : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x-y) y
  linarith only [pow_le_pow_left₀ (norm_nonneg x) h 2,sq_nonneg (‖x-y‖ - ‖y‖)]

/-- Transfer of an arbitrary measurement event between two physical kets. -/
theorem event_bound (S : Finset (Fin n → Bool)) (v w : Register n) :
    ∑ x ∈ S, ‖v x‖^2 ≤ 2*‖v-w‖^2 + 2 * ∑ x ∈ S, ‖w x‖^2 := by
  refine (Finset.sum_le_sum (s := S) (fun x _ => pointwise (v x) (w x))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,EuclideanSpace.norm_sq_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _))
    (by norm_num)) le_rfl

/-- Output probability of a relative deviation by ε/2 or more
from Hamming density one half. -/
def offCenter (n : ℕ) (T ε : ℝ) := ∑ x ∈ outside n ε, mass n T 1 x

/-- A finite bound in terms of the duration and the input variance. -/
theorem off_center_bound (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    offCenter n (duration n) ε ≤ 2*(4/((n:ℝ)+1))^2 + 2*(1/(ε^2*n)) := by
  refine (event_bound (outside n ε) (run n (duration n) 1) (uniform (Fin n))).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (short_distance hn) 2)
      (by norm_num))
    (mul_le_mul_of_nonneg_left (input_tail (by omega : 0 < n) hε) (by norm_num))

/-- At the chosen durations, the output Hamming density converges
to one half in probability. -/
theorem centered {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => offCenter n (duration n) ε) atTop (𝓝 0) := by
  have ha := ((tendsto_const_nhds (x := (4:ℝ))).div_atTop size_limit).pow 2
  have hb := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (show 0 < ε^2 by positivity))
  have h := (ha.const_mul 2).add (hb.const_mul 2)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact off_center_bound hn hε

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow
