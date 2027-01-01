/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of the full finite partition function

In the cold region compare with a second product partition function.
At high temperatures count all strings of small Hamming weight, using
the same tilt as for the time-dependent transitions.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

open Finset
variable {n : ℕ} {r : ℝ}

private theorem sum_tilt (n : ℕ) :
    ∑ z : Bits n, tilt n (hammingWeight z) = (255/128:ℝ)^n := by
  have h := tilt_initial n
  simp only [avg,fair_mass,← mul_sum] at h
  apply mul_left_cancel₀ (by positivity : (1/2:ℝ)^n ≠ 0)
  rw [h,← mul_pow]
  norm_num

private theorem savings {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (h : (1+x/2000)*a ≤ b) (n : ℕ) :
    (n:ℝ)*(x*a^n) ≤ 2000*b^n := by
  have hh := pow_le_pow_left₀ (by positivity) h n
  rw [mul_pow] at hh
  have hg := one_add_mul_le_pow (show -(2:ℝ) ≤ x/2000 by linarith) n
  have hp := (mul_le_mul_of_nonneg_right hg (pow_nonneg ha n)).trans hh
  linarith only [hp,pow_nonneg ha n]

private theorem cool (hr : 0 ≤ r) (hu : r ≤ 999/1000) :
    (1+r/2000)*(1+r^7) ≤ 1+r := by
  have h₁ := pow_le_pow_of_le_one hr (show r ≤ 1 by linarith) (by decide : 2 ≤ 7)
  have h₂ : r^7 ≤ (999/1000)*r :=
    h₁.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hu hr)
  have h₃ : r^7 ≤ 1 := pow_le_one₀ hr (by linarith)
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ hr]

/-- Additional unnormalized Gibbs mass is at most 2000/n times
the linear partition function. This holds from infinite temperature
through the frozen endpoint. -/
theorem additional (hn : 0 < n) (b : Bath) :
    (n:ℝ)*(∑ z : Bits n, excess b z) ≤ 2000*(1+b.rate)^n := by
  have hr := b.rate_bounds.1
  rcases le_total b.rate (999/1000) with h|h
  · have hu := sum_le_sum (s := univ) (fun z : Bits n => fun _ => excess_power hn b z)
    rw [← mul_sum,power_sum] at hu
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
      (savings hr (by positivity) (cool hr h) n)
  · have hu := sum_le_sum (s := univ) (fun z : Bits n => fun _ => excess_tilt hn b z)
    rw [sum_tilt] at hu
    have hh := savings zero_le_one (show (0:ℝ) ≤ 255/128 by norm_num)
      (show (1+1/2000)*(255/128) ≤ 1+b.rate by linarith) n
    rw [one_mul] at hh
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans hh

/-- The actual partition function is the linear one plus the excess. -/
theorem partition (n : ℕ) (b : Bath) :
    ∑ z : Bits n, thermal b (energy z) =
      (1+b.rate)^n + ∑ z : Bits n, excess b z := by
  unfold excess
  rw [sum_sub_distrib,base_sum]
  ring

/-- Every prescribed Gibbs law can be normalized. -/
theorem partition_pos (hn : 0 < n) (b : Bath) :
    0 < ∑ z : Bits n, thermal b (energy z) := by
  rw [partition]
  have hr := b.rate_bounds.1
  exact add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg fun z _ => excess_nonneg hn b z)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
