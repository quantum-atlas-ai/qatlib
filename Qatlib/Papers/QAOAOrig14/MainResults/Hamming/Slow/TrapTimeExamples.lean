/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapFastBorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two vanishing physical durations with opposite limits
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


open Filter
open scoped Topology

/-- The theorem includes all zero-rate sequences eventually bounded
below by a positive constant, without requiring monotonicity. -/
theorem of_eventual_floor {T : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ n : ℕ in atTop, c ≤ T n)
    (hr : Tendsto (fun n => log (T n)/n) atTop (𝓝 0)) : TimeRange T := by
  refine ⟨tendsto_atTop_mono' atTop ?_ (constant_duration hc).1,hr⟩
  filter_upwards [hf] with n h
  exact mul_le_mul_of_nonneg_left h (sqrt_nonneg _)

/-- A positive physical duration of n^(-1/4) for nonempty instances. -/
def fourthRootTime (n : ℕ) : ℝ :=
  if n = 0 then 1 else (√(√(n:ℝ)))⁻¹

/-- The example is strictly positive for all sizes. -/
theorem fourthRootTime_pos (n : ℕ) : 0 < fourthRootTime n := by
  unfold fourthRootTime
  split
  · exact one_pos
  · have : 0 < n := by omega
    positivity

private theorem roots :
    Tendsto (fun n : ℕ => √(√(n:ℝ))) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- This concrete example has vanishing physical duration. -/
theorem fourthRootTime_zero : Tendsto fourthRootTime atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp roots).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,fourthRootTime,ite_eq_right hn.ne']

/-- The example is in the proven trapping range. -/
theorem fourthRootTime_range : TimeRange fourthRootTime := by
  constructor
  · refine roots.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [fourthRootTime,ite_eq_right hn.ne',← div_eq_mul_inv,eq_div_iff (by positivity),
      ← sq, sq_sqrt (sqrt_nonneg _)]
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (hl.div_const 4).neg
  rw [zero_div,neg_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [fourthRootTime,ite_eq_right hn.ne',log_inv,log_sqrt (sqrt_nonneg _),
    log_sqrt (Nat.cast_nonneg _)]
  ring

/-- Two positive durations both tend to zero and have zero logarithmic
rate. The probability of the rightmost quarter tends to one for
n^(-1/4) and to zero for (n+1)^(-4) on the very same Hamiltonian path. -/
theorem shrinking_contrast :
    Tendsto fourthRootTime atTop (𝓝 0) ∧ Tendsto duration atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => log (fourthRootTime n)/n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => log (duration n)/n) atTop (𝓝 0) ∧
    Tendsto (fun n => high n (fourthRootTime n)) atTop (𝓝 1) ∧
    Tendsto (fun n => high n (duration n)) atTop (𝓝 0) :=
  ⟨fourthRootTime_zero,duration_zero,fourthRootTime_range.2,logarithmic_rate,
    fourthRootTime_range.high_one,high_zero⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
