/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential time for the actual readout of high-weight solutions

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Motion

open Real
open scoped Topology

/-- Uniform envelope for the amplitude at times through the square root
of the inverse tail bound. -/
def cap (ε M : ℝ) (k n : ℕ) :=
  exp (-(n:ℝ)*ε^2) + ((M+1)*(n:ℝ)^(k+1)) * exp (-(n:ℝ)*(ε^2/2))

/-- Any polynomial correction is dominated by the second exponential. -/
theorem vanishes (he : 0 < ε) (M : ℝ) (k : ℕ) :
    Tendsto (cap ε M k) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-(ε^2))).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos he)))
  have h' := (tendsto_pow_const_mul_const_pow_of_lt_one (k+1)
    (exp_pos (-(ε^2/2))).le (exp_lt_one_iff.mpr (by have := sq_pos_of_pos he; linarith))).const_mul
      (M+1)
  have e : cap ε M k = fun n : ℕ => exp (-(ε^2))^n +
      (M+1)*((n:ℝ)^(k+1)*exp (-(ε^2/2))^n) := by
    funext n
    unfold cap
    rw [← exp_nat_mul, ← exp_nat_mul, mul_neg, mul_neg, neg_mul, neg_mul, mul_assoc]
  rw [e]
  simpa using h.add h'

/-- All times in the specified range fail uniformly over this cost class.
The final event includes every global minimizer. -/
theorem bounded_time {k : ℕ} (hn : 1 ≤ n) (he : 0 < ε) (hM : 0 ≤ M)
    (ha : Tail.Agrees f ε) (hf : ∀ x, |f x| ≤ M*(n:ℝ)^k)
    {y : Reg n} (hy : f y < 0) (ht : 0 < T) (ht' : T ≤ exp (n*(ε^2/2))) :
    Real.sqrt (success f T) ≤ cap ε M k n := by
  refine (finite_time ha (Tail.scale hn hM hf) he.le hy ht).trans ?_
  rw [add_mul, one_mul, cap]
  apply add_le_add_right
  have hm : 0 ≤ (M+1)*(n:ℝ)^(k+1) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' hm)
    (exp_pos _).le) ?_
  rw [mul_comm (exp _), mul_assoc, ← exp_add, show (n:ℝ)*(ε^2/2) + -n*ε^2 =
      -(n:ℝ)*(ε^2/2) by ring]

/-- For every fixed positive desired success probability, sufficiently large
instances require an exponentially long physical evolution. The schedule is
linear, and the condition only concerns the final measurement. -/
theorem necessary (he : 0 < ε) (k : ℕ) (hM : 0 ≤ M) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Reg n → ℝ, Tail.Agrees f ε →
      (∀ x, |f x| ≤ M*(n:ℝ)^k) → (∃ y, f y < 0) →
      ∀ T > 0, d ≤ success f T → exp (n*(ε^2/2)) < T := by
  filter_upwards [eventually_ge_atTop 1,
    (vanishes he M k).eventually (gt_mem_nhds (sqrt_pos.mpr hd))] with n hn h
  rintro g ha hf ⟨y,hy⟩ τ ht hs
  exact lt_of_not_ge fun hτ => not_lt.mpr
    ((sqrt_le_sqrt hs).trans (bounded_time hn he hM ha hf hy ht hτ)) h

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
