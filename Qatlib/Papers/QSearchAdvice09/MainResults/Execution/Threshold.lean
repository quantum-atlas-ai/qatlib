/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Sharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reciprocal advice and the exact harmonic cutoff

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior.Zipf
open Strategy.Unknown
variable {n : ℕ}

/-- Last rank where the reciprocal weight is at least uniform. -/
def threshold (n : ℕ) := ⌊(n:ℝ) / harmSum n⌋₊

theorem normalizer (n : ℕ) : powerLawMass (-1) n = harmSum n := by
  rw [powerLawMass_eq_sumPow,sumPow_neg_one]

theorem harmonic (hn : 1 ≤ n) : 1 ≤ harmSum n ∧ harmSum n ≤ n := by
  refine ⟨by rw [← normalizer];exact mass_one (by norm_num) hn,?_⟩
  have hu (i : ℕ) (_ : i ∈ range n) : 1 / ((i:ℝ)+1) ≤ 1 :=
    div_le_self zero_le_one (by simp)
  simpa [harmSum] using sum_le_sum hu

theorem range_bound (hn : 1 ≤ n) : 1 ≤ threshold n ∧ threshold n ≤ n ∧
    (threshold n:ℝ) ≤ n / harmSum n ∧ n / harmSum n < (threshold n:ℝ) + 1 := by
  obtain ⟨ha,hb⟩ := harmonic hn
  have hc := zero_lt_one.trans_le ha
  have hf : (threshold n:ℝ) ≤ n / harmSum n := Nat.floor_le (by positivity)
  refine ⟨Nat.le_floor ?_,?_,hf,Nat.lt_floor_add_one _⟩
  · rw [Nat.cast_one,le_div_iff₀ hc,one_mul]
    exact hb
  · exact_mod_cast hf.trans (div_le_self (Nat.cast_nonneg _) ha)

theorem probability (x : Fin n) :
    powerLawProb (-1) n x = 1/(((x.val:ℝ)+1) * harmSum n) := by
  rw [powerLawProb,normalizer,Real.rpow_neg_one]
  rw [div_eq_mul_inv,one_div,mul_inv]

theorem boundary (hn : 1 ≤ n) (x : Fin n) :
    x.val < threshold n ↔ 1/(n:ℝ) ≤ powerLawProb (-1) n x := by
  have hn' : 0 < n := hn
  have hh := zero_lt_one.trans_le (harmonic hn).1
  rw [probability,one_div_le_one_div (by positivity) (by positivity),
    ← le_div_iff₀ hh,show (x.val:ℝ)+1 = ((x.val+1:ℕ):ℝ) by push_cast;rfl,
    ← Nat.le_floor_iff (by positivity)]
  exact Iff.rfl

theorem exact_weight {y : ℝ} (hn : 1 ≤ n) :
    y * Schedule.scale n y =
    if 1/(n:ℝ) ≤ y then Real.sqrt y else Real.sqrt n * y := by
  rw [Schedule.scale]
  have hn' : 0 < n := hn
  rcases lt_trichotomy (1/(n:ℝ)) y with h|rfl|h
  · rw [ite_eq_left h,ite_eq_left h.le,mul_one_div,div_sqrt_self y
      ((show 0 < 1/(n:ℝ) by positivity).trans h)]
  · rw [ite_eq_right (lt_irrefl _),ite_eq_left le_rfl,Real.sqrt_div (by norm_num),Real.sqrt_one]
    field_simp
    simp [Real.sq_sqrt]
  · rw [ite_eq_right (not_lt.mpr h.le),ite_eq_right (not_le.mpr h),mul_comm]

end Prior.Zipf

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
