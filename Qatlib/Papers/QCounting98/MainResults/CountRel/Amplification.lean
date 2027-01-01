/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Precision

@[expose] public section

/-!
# Bounding the total risk of stopping too early
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.CountRel

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N t c : ℕ}

private theorem halve {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n * a) :
    ((1 + a)⁻¹ : ℝ) ^ n ≤ 1 / 2 := by
  have hp : (2 : ℝ) ≤ (1+a)^n :=
    (show (2 : ℝ) ≤ 1 + n * a by linarith).trans (one_add_mul_le_pow (by linarith) n)
  rw [inv_pow, one_div]
  exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr hp

/-- A block of ten thousand pairs reduces the premature-stop bound by a factor two.
Bernoulli's inequality avoids expanding a large rational power. -/
theorem half_block : (9999 / 10000 : ℝ) ^ 10000 ≤ 1 / 2 := by
  rw [show (9999 / 10000 : ℝ) = (1 + 1 / 9999)⁻¹ by norm_num]
  exact halve (by norm_num) (by norm_num)

/-- Per-stage bound for an early stop. -/
def risk (N : ℕ) : ℝ := (9999 / 10000 : ℝ) ^ pairs N

/-- The premature-stop bound is nonnegative for every database size. -/
theorem risk_nonneg (N : ℕ) : 0 ≤ risk N := pow_nonneg (by norm_num) _

/-- The total failure allowance over the relevant logarithmic prefix is at most .002. -/
theorem total_risk (hn : 2 ≤ N) :
    ((Nat.log 2 N : ℝ) + 2) * risk N ≤ 1 / 500 := by
  let l := Nat.log 2 N
  let d := Nat.log 2 l
  have hl : 1 ≤ l := Nat.log_pos (by decide) hn
  have hd : (l : ℝ) < 2 * 2 ^ d := by
    have h : l < 2 * 2 ^ d := by
      rw [← pow_succ']
      exact Nat.lt_pow_succ_log_self (by decide) l
    exact_mod_cast h
  have h₁ : risk N ≤ (1 / 2 : ℝ) ^ (d+12) := by
    rw [risk, pairs, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by norm_num) _) half_block _
  have h₂ : ((l : ℝ) + 2) ≤ 6 * 2 ^ d := by
    have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  refine le_trans (mul_le_mul h₂ h₁ (risk_nonneg N) (by positivity)) ?_
  rw [one_div, inv_pow, pow_add]
  field_simp
  norm_num

end Qatlib.Papers.QCounting98.MainResults.CountRel
