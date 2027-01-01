/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.LowerBound
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Certified arithmetic for the three-position comparison
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic

open scoped Classical
open Real (sqrt pi)

open Finset hiding pi
open Real (sin cos log eulerMascheroniConstant)

variable {n k j : ℕ}



/-- Leading expression in (2.30), omitting the big-O remainder. -/
def approximation (n : ℕ) :=
  2 / pi * (log (n:ℝ) + eulerMascheroniConstant + log (8/pi))

/-- Rounding each reciprocal upwards gives an integer upper certificate. -/
def ceilings (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => ceilings d m + (d+m)/(m+1)

theorem ceiling_sum (d n : ℕ) : (d:ℝ) * (harmonic n:ℝ) ≤ ceilings d n := by
  induction n with
  | zero => simp [ceilings]
  | succ m ih =>
    have h : d ≤ (d+m)/(m+1)*(m+1) := by
      have he := Nat.div_add_mod (d+m) (m+1)
      have hm : (d+m)%(m+1) < m+1 := Nat.mod_lt _ (by omega)
      rw [Nat.mul_comm] at he
      omega
    rw [harmonic_succ, Rat.cast_add, mul_add, ceilings, Nat.cast_add (ceilings d m)]
    refine add_le_add ih ?_
    rw [Rat.cast_inv, Rat.cast_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact_mod_cast h

theorem harmonic_bound : (harmonic 245:ℝ) < 60806 / 10000 := by
  have h : ceilings 10000000 245 < 60806000 := by decide +kernel
  have h' : (ceilings 10000000 245:ℝ) < 60806000 := by exact_mod_cast h
  have he := ceiling_sum 10000000 245
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he, h']

theorem log_bound : log 3 + log (8/pi) + 5 * log 2 < log 245 := by
  rw [← show ((5:ℕ):ℝ)*log 2 = 5*log 2 by norm_num, ← Real.log_pow,
    ← Real.log_mul (by norm_num) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_lt_log (by positivity)
  have h := Real.pi_gt_d4
  field_simp
  linarith

theorem approximation_three : approximation 3 < 999/1000 * (5/3) := by
  have hg := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 245
  rw [Real.eulerMascheroniSeq', ite_eq_right (by decide)] at hg
  norm_num only [Nat.cast_ofNat] at hg
  rw [approximation, div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
  norm_num only [Nat.cast_ofNat]
  linarith only [hg, log_bound, harmonic_bound, Real.log_two_gt_d9, Real.pi_gt_d4]

end Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic
