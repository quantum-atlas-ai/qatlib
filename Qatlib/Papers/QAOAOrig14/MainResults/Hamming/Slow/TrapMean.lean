/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapLayerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite mean-square bound on the true output
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


variable {T : ℝ}

/-- Terminal mean-square displacement from all-ones density,
evaluated on the actual quantum trajectory. -/
def displacement (n : ℕ) (T : ℝ) :=
  ∑ i : Fin (n+1), deviation n i.val*‖evolved n T 1 i‖^2

/-- This particular moment is a nonnegative observable. -/
theorem displacement_nonneg (n : ℕ) (T : ℝ) : 0 ≤ displacement n T :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem weighted_layer (hn : 10000 ≤ n) (v : Sector n) (i : Fin (n+1)) :
    ‖window n 1 (side n v) i‖^2 + peak^2*(deviation n i.val*‖v i‖^2) ≤
      (peak^2+2/n)*‖v i‖^2 := by
  rw [window_endpoint,side_apply]
  split
  · rename_i h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_right (layer_bound hn i h) (sq_nonneg ‖v i‖)]
  · rw [mul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,← mul_assoc]
    have h := (deviation_range (by omega : 0 < n) (by omega : i.val ≤ n)).2
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_of_le_one_right (sq_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))

/-- The signal and displacement cannot both be large. The inequality
also charges the discarded side of the cut at its full mass. -/
theorem moment (hn : 10000 ≤ n) (T : ℝ) :
    signal n T 1^2 + peak^2*displacement n T ≤ peak^2+2/n := by
  have h := sum_le_sum (s := Finset.univ) (fun i _ => weighted_layer hn (evolved n T 1) i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← EuclideanSpace.norm_sq_eq,
    ← EuclideanSpace.norm_sq_eq,evolved_norm,one_pow,mul_one] at h
  exact h

/-- The complete finite error separates a free endpoint interval
length δ from terms which vanish for every fixed positive δ. -/
theorem finite_displacement (hr : Ready n δ) (hδ : δ ∈ Ioc (0:ℝ) (1/10)) (ht : 0 < T) :
    peak^2*displacement n T ≤ 2/n +
      2*peak*(4*δ+(prefixError n δ T + δ*(T*leak n))) := by
  have hp : 0 ≤ peak := by unfold peak;positivity
  have he := mul_le_mul_of_nonneg_left (terminal_signal hr hδ ht) hp
  linarith only [he,moment hr.1 T,sq_nonneg (signal n T 1-peak)]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
