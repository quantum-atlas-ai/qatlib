/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.EndRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Checking the size of the low shell at fifteen bits

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


namespace RowWitness

open EndBand

variable {q : ℝ}

/-- A finite logarithm comparison gives the required upper bracket. -/
theorem entropy_eighth : 49/100 < entropy (1/8) := by
  have h : (2:ℝ)^4 * 7^7 < 8^8 := by norm_num
  have hl := Real.log_lt_log (by norm_num : (0:ℝ) < 2^4*7^7) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_pow] at hl
  norm_num at hl
  rw [entropy,lt_div_iff₀ (Real.log_pos (by norm_num)),show (1:ℝ)-1/8 = 7/8 by norm_num,
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (8:ℝ) ≠ 0),
    Real.log_div (by norm_num : (7:ℝ) ≠ 0) (by norm_num : (8:ℝ) ≠ 0),Real.log_one]
  linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]

/-- Tangent inequality for positive masses. -/
theorem log_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a*(Real.log b - Real.log a) ≤ b-a := by
  rw [← Real.log_div hb.ne' ha.ne']
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rwa [mul_sub,mul_div_cancel₀ _ ha.ne',mul_one] at h

/-- Binary entropy is increasing on the lower half of its domain. -/
theorem increasing {p : ℝ} (hp : 0 < p) (hle : p ≤ q) (hq : q ≤ 1/2) :
    entropy p ≤ entropy q := by
  have h := log_ratio hp (hp.trans_le hle)
  have h' := log_ratio (a := 1-p) (b := 1-q) (by linarith) (by linarith)
  have hl := Real.log_le_log (hp.trans_le hle) (show q ≤ 1-q by linarith)
  unfold entropy
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hl)]

/-- The original entropy constraint places the threshold strictly between one and two. -/
theorem width (h : Cut q) : 1 < 15*q ∧ 15*q < 2 := by
  have ht : q < 1/8 := by
    by_contra! he
    have hi := increasing (by norm_num : (0:ℝ) < 1/8) he h.2.1.le
    linarith [h.2.2,entropy_eighth]
  constructor <;> linarith [h.1]

/-- The low sites on page fifteen exclude the zero site. -/
def lowSite (π : Equiv.Perm (Bits 15)) (q : ℝ) (x : Bits 15) :=
  1 ≤ cost π x ∧ cost π x ≤ 15*q

/-- Exactly the images of the weight-one strings occur. -/
theorem singleton_cost (h : Cut q) (π : Equiv.Perm (Bits 15)) (x : Bits 15) :
    lowSite π q x ↔ weight (π.symm x) = 1 := by
  obtain ⟨ha,hb⟩ := width h
  unfold lowSite cost
  constructor
  · rintro ⟨he,hx⟩
    have hy : (weight (π.symm x):ℝ) < 2 := hx.trans_lt hb
    have ht : weight (π.symm x) < 2 := by exact_mod_cast hy
    have hu : 1 ≤ weight (π.symm x) := by exact_mod_cast he
    omega
  · intro hw
    rw [hw,Nat.cast_one]
    exact ⟨le_rfl,ha.le⟩

end RowWitness

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
