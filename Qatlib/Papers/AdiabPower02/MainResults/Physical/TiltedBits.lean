/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Reference
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.ExponentialMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential moments under a possibly biased product law

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Tail

/-- The one-coordinate contribution to twice the centered Hamming weight. -/
def mark (b : Bool) : ℝ := if b then 1 else -1

/-- Multiplicative law for an identically prepared register. -/
def probability (p : Bool → ℝ) (x : Reg n) : ℝ := ∏ i, p (x i)

/-- The support-cardinality convention agrees with the coordinate-sum convention. -/
theorem centered (x : Reg n) : ∑ i, mark (x i) = 2 * weightPot x - n := by
  rw [← Hamming.cost_eq, IndependentRegister.cost, Finset.mul_sum]
  have hn : (n:ℝ) = ∑ _i : Fin n, (1:ℝ) := by simp
  rw [hn, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> norm_num [mark]

/-- Exact product formula for the centered exponential moment. -/
theorem moment (n : ℕ) (p : Bool → ℝ) (t : ℝ) :
    (∑ x : Reg n, probability p x * Real.exp (t * (2 * weightPot x - n))) =
      (p true * Real.exp t + p false * Real.exp (-t))^n := by
  have he (x : Reg n) : probability p x * Real.exp (t * (2 * weightPot x - n)) =
      ∏ i, p (x i) * Real.exp (t * mark (x i)) := by
    rw [← centered, Finset.mul_sum, Real.exp_sum, probability, Finset.prod_mul_distrib]
  simp_rw [he]
  have hf : (∑ x : Reg n, ∏ i, p (x i) * Real.exp (t * mark (x i))) =
      ∏ _i : Fin n, ∑ b : Bool, p b * Real.exp (t * mark b) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [hf]
  simp [mark]

/-- When the one-bit probability is at most one half, the positive exponential
moment cannot exceed that of a fair coin. -/
theorem one_bit {p : Bool → ℝ} (h : p true + p false = 1)
    (hp : p true ≤ 1/2) (ht : 0 ≤ t) :
    p true * Real.exp t + p false * Real.exp (-t) ≤ Real.exp (t^2/2) := by
  have hle : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  refine le_trans ?_ (Real.cosh_le_exp_half_sq t)
  rw [Real.cosh_eq]
  rw [show p false = 1 - p true by linarith]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hle)]

/-- A dimension-dependent moment bound uniform over the one-bit biases. -/
theorem estimate (n : ℕ) {p : Bool → ℝ} (ha : ∀ b, 0 ≤ p b)
    (h : p true + p false = 1) (hp : p true ≤ 1/2) (ht : 0 ≤ t) :
    (∑ x : Reg n, probability p x * Real.exp (t * (2 * weightPot x - n))) ≤
      Real.exp (n * (t^2/2)) := by
  rw [moment, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg (ha true) (Real.exp_pos _).le)
    (mul_nonneg (ha false) (Real.exp_pos _).le)) (one_bit h hp ht) n

end Tail

end Qatlib.Papers.AdiabPower02.MainResults.Physical
