/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The exact continuous optimizer and integer rounding in the oscillator bounds
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open SourceTermCount

/-- Logarithm of the order-dependent factor in (15) when
z = log(M t/ε). -/
def logFactor (p z : ℝ) := 2*p*Real.log 5 + z/(2*p)

/-- Continuous optimizer for z positive, before enforcing p ≥ 1
or rounding to a positive integer. -/
def best (z : ℝ) := Real.sqrt (z / Real.log 5) / 2

/-- The derivative-free square identity determining both the
continuous minimum and its equality condition. -/
theorem square_identity {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) :
    (logFactor p z - 2 * Real.sqrt (z*Real.log 5)) * (2*p*Real.log 5) =
    (2*p*Real.log 5 - Real.sqrt (z*Real.log 5))^2 := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hs := Real.sq_sqrt (show 0 ≤ z * Real.log 5 by positivity)
  unfold logFactor
  rw [sub_mul,add_mul,show z/(2*p)*(2*p*Real.log 5) = z*Real.log 5 by field_simp]
  linear_combination -hs

/-- No positive real or integer order beats this order-dependent factor. -/
theorem factor_lower {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) :
    2 * Real.sqrt (z*Real.log 5) ≤ logFactor p z := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h0 := (square_identity hp hz).trans_ge (sq_nonneg _)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h0 (by positivity))

/-- The two terms at the minimizing order coincide. -/
theorem best_identity {z : ℝ} (hz : 0 ≤ z) :
    2 * best z * Real.log 5 = Real.sqrt (z * Real.log 5) := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  unfold best
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  calc
    _ = Real.sqrt (z/Real.log 5) * Real.sqrt ((Real.log 5)^2) := by rw [Real.sqrt_sq h5.le]
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp

/-- At positive z the continuous minimizer is unique. -/
theorem factor_eq_iff {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    logFactor p z = 2 * Real.sqrt (z*Real.log 5) ↔ p = best z := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  rw [← sub_eq_zero,← mul_eq_zero_iff_right (by positivity : 2*p*Real.log 5 ≠ 0),
    square_identity hp hz.le,sq_eq_zero_iff,sub_eq_zero,← best_identity hz.le]
  exact ⟨fun h => by nlinarith [mul_right_cancel₀ h5.ne' h],fun h => by rw [h]⟩

/-- Rounding the continuous choice upward and imposing p ≥ 1
increases its logarithmic objective by at most 2 log 5. -/
theorem rounded_upper {z : ℝ} (hz : 0 ≤ z) :
    let p := max 1 (Nat.ceil (best z))
    logFactor p z ≤ 2 * Real.sqrt (z*Real.log 5) + 2 * Real.log 5 := by
  let p := max 1 (Nat.ceil (best z))
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hb : 0 ≤ best z := by unfold best; positivity
  have hp : 0 < (p:ℝ) := by unfold p; positivity
  have h1 : best z ≤ p := (Nat.le_ceil _).trans (by unfold p; exact_mod_cast le_max_right _ _)
  have h2 : (p:ℝ) ≤ best z + 1 := by
    unfold p
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hb).le
  have hh := best_identity hz
  have he : z = 2 * best z * Real.sqrt (z*Real.log 5) := by
    apply mul_right_cancel₀ h5.ne'
    calc
      _ = (Real.sqrt (z*Real.log 5))^2 := (Real.sq_sqrt (by positivity)).symm
      _ = _ := by rw [← hh]; ring
  have h3 : z / (2*p) ≤ Real.sqrt (z*Real.log 5) := by
    rw [div_le_iff₀ (by positivity)]
    exact he.trans_le (by rw [mul_comm (Real.sqrt _)]; gcongr)
  change logFactor p z ≤ _
  unfold logFactor
  linarith [mul_le_mul_of_nonneg_right h2 h5.le]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
