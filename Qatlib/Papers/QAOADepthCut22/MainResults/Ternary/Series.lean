/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Rounding
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A shared exponential remainder bound

The same 80-term expansion supplies the real exponential and the
sine and cosine of every phase. Only an upper bound of four on the
argument norm is required.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Ball

/-- Horner form with n further terms and initial denominator index j+1. -/
def horner (z : ℂ) : ℕ → ℕ → ℂ
  | 0,_ => 1
  | n+1,j => 1 + z * horner z n (j+1) / (↑(j+1:ℕ):ℂ)

private theorem horner_sum (z : ℂ) (n j : ℕ) :
    horner z n j =
      ∑ k ∈ Finset.range (n+1), z^k * (j.factorial : ℂ) / (j+k).factorial := by
  induction n generalizing j with
  | zero => simp [horner,div_self (show (j.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero j)]
  | succ n ih =>
    rw [horner,Finset.sum_range_succ',ih,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul,add_comm 1]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have he : (j+1+k) = (j+(k+1)) := by omega
      rw [he,Nat.factorial_succ j,pow_succ]
      push_cast
      have hj : (↑j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      field_simp
    · simp [div_self (show (j.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero j)]

private theorem series_eq (z : ℂ) :
    horner z 79 0 = ∑ k ∈ Finset.range 80, z^k / (k.factorial : ℂ) := by
  rw [horner_sum]
  simp only [Nat.factorial_zero,Nat.cast_one,mul_one,zero_add]

private theorem tail_size :
    (4:ℝ)^80 / (Nat.factorial 80:ℝ) * 2 ≤ 1/(unit:ℝ) := by
  have h : 4^80 * 2 * unit ≤ Nat.factorial 80 := by decide +kernel
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) unit_real_pos,one_mul]
  exact_mod_cast h

/-- The truncation error is at most one dyadic unit in complex norm. -/
theorem tail_bound {z : ℂ} (hz : ‖z‖ ≤ 4) :
    ‖horner z 79 0 - Complex.exp z‖ ≤ 1/(unit:ℝ) := by
  have h : ‖z‖ / ((80:ℕ).succ:ℝ) ≤ 1/2 := by
    norm_num
    linarith
  rw [series_eq,norm_sub_rev]
  refine (Complex.exp_bound' h).trans (le_trans ?_ tail_size)
  gcongr

end Ball

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
