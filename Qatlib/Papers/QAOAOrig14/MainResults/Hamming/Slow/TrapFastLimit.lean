/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapFastPrefix
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical times including positive constants and decreasing sequences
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
variable {T : ℕ → ℝ}

/-- The new range includes every fixed positive duration and some
decreasing durations. The upper condition is the original zero
exponential rate in the physical units of the unscaled example. -/
def TimeRange (T : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => √(n:ℝ)*T n) atTop atTop ∧
  Tendsto (fun n => log (T n)/n) atTop (𝓝 0)

/-- The lower scale condition implies eventual positivity of
the physical durations, with no restriction at the finitely many
irrelevant initial sizes. -/
theorem TimeRange.positive (h : TimeRange T) :
    ∀ᶠ n : ℕ in atTop, 0 < T n := by
  filter_upwards [h.1.eventually (eventually_gt_atTop 0)] with n hn
  exact pos_of_mul_pos_right hn (sqrt_nonneg _)

/-- A fixed positive physical duration is in the new range. -/
theorem constant_duration {t : ℝ} (ht : 0 < t) : TimeRange (fun _ => t) :=
  ⟨(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const ht,
    (tendsto_const_nhds (x := log t)).div_atTop tendsto_natCast_atTop_atTop⟩

/-- Every previously covered growing subexponential sequence is
still covered by the sharper estimate. -/
theorem of_growing (ht : SlowDuration T) : TimeRange T :=
  ⟨(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_atTop₀ ht.1,ht.2⟩

/-- The square-root-scaled durations themselves grow at zero
exponential rate. -/
theorem TimeRange.scaled (h : TimeRange T) :
    SlowDuration (fun n : ℕ => √(n:ℝ)*T n) := by
  refine ⟨h.1,?_⟩
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (hl.div_const 2).add h.2
  rw [zero_div,zero_add] at hh
  apply hh.congr'
  filter_upwards [h.positive,eventually_ge_atTop 1] with n ht hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [log_mul (by positivity) ht.ne',log_sqrt hp.le]
  ring

/-- The actual duration times the interface norm vanishes. -/
theorem TimeRange.vanish (h : TimeRange T) :
    Tendsto (fun n => T n*leak n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    h.scaled.vanish ?_ ?_
  · filter_upwards [h.positive] with n hn
    exact mul_nonneg hn.le (leak_nonneg n)
  filter_upwards [h.positive,eventually_ge_atTop 1] with n ht hn
  have hs : 1 ≤ √(n:ℝ) := by
    simpa using sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht.le hs) (leak_nonneg n)

/-- All errors on any fixed prefix tend to zero throughout the
new range. No divergence of the unscaled duration is required. -/
theorem TimeRange.prefix_error (h : TimeRange T) (hd : δ ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => fastError n δ (T n)) atTop (𝓝 0) := by
  have ht := ((h.vanish.const_mul (1-δ)).add
    ((polynomial_leak 3).const_mul (12/δ+21))).add
    ((tendsto_const_nhds (x := prefixFactor δ)).div_atTop
      (h.1.const_mul_atTop (sub_pos.mpr hd.2)))
  have h₀ := ((tendsto_const_nhds (x := (400:ℝ))).div_atTop
    tendsto_natCast_atTop_atTop).sqrt
  have he := ht.add h₀
  simp only [mul_zero,zero_add,sqrt_zero] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  unfold fastError
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
