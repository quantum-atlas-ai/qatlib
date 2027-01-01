/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Angle
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Marginal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expected Hamming weight after one layer

The choice of phase centers the exact difference at the mean of the
input distribution. Its second moment controls each one-site marginal,
giving a bound on the expected output weight independent of the size.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming

open Real OneStep
open Qatlib.Papers.AdiabVsAnn02.MainResults (bitToNat hammingWeight)
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (spin)

variable {m : ℕ}

/-- The spectator spin imbalance is twice the signed deviation of
the spectator weight from its real center. -/
theorem imbalance (i : Fin (m+1)) (x : Fin (m+1) → Bool) :
    (m : ℝ) - 2 * others i x = ∑ j ∈ Finset.univ.erase i, spin (x j) := by
  have he (b : Bool) : spin b = 1 - 2 * (bitToNat b : ℝ) := by
    cases b <;> norm_num [bitToNat,spin]
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,others,Nat.cast_sum]
  simp [Finset.card_erase_of_mem]

/-- Expected square of the imbalance at the input. -/
theorem imbalance_moment (i : Fin (m+1)) :
    average (fun x => ((m : ℝ)-2*others i x)^2) = m := by
  simp only [imbalance,second_moment]
  simp [Finset.card_erase_of_mem]

/-- The measured distribution of the depth-one circuit on n bits. -/
def output (n : ℕ) (x : Fin n → Bool) :=
  probability (single (π/4)) (single (angle (n-1 : ℕ))) cost x

/-- Occupation probability of any site. -/
theorem site_bound (hm : 1 ≤ m) (i : Fin (m+1)) :
    ∑ x, output (m+1) x * (bitToNat (x i) : ℝ) ≤
      (169 * π^2 / (16 * ((m:ℝ)+6)^2)) * m := by
  simp only [output,Nat.add_sub_cancel,occupation]
  conv_rhs => arg 2; rw [← imbalance_moment i]
  rw [← average_mul]
  apply average_le
  intro x
  exact residual_bound (by exact_mod_cast hm) (by positivity) (by exact_mod_cast others_le i x)

private theorem total_bound (m : ℝ) (hm : 0 ≤ m) :
    (m+1) * ((169 * π^2 / (16 * (m+6)^2)) * m) ≤ 169 * π^2 / 16 := by
  have hi : (m+1)*m ≤ (m+6)^2 := by nlinarith
  have hp : 0 < m+6 := by linarith
  field_simp
  simpa [mul_comm] using hi

/-- Uniform bound on the expected Hamming weight. The two angles
are π/4 and 4π/((n−1)(n+5)) for the unscaled finite cost. -/
theorem expected_weight {n : ℕ} (hn : 3 ≤ n) :
    ∑ x, output n x * (hammingWeight x : ℝ) ≤ 169 * π^2 / 16 := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [hammingWeight,Nat.cast_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (fun i _ => site_bound (m := m) (by omega) i)).trans
    simpa using total_bound m (by positivity)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming
