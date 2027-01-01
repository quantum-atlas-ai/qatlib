/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.TwoPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The bias parameter, signed gain and error comparison for every positive cap

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open GeneralAncilla
variable {s L : ℝ}

namespace Bias

/-- The surviving signed amplitude factor. -/
def factor (ε r : ℝ) := 1-2*r*(1-ε)

/-- The squared rate suffices to order errors even when a sign alternates. -/
theorem rate (ε r : ℝ) (q : ℕ) :
    generalError ε r q = ε * (factor ε r ^ 2)^q := by
  rw [generalError_eq_pow,factor,pow_mul]

/-- The balanced coin recovers the odd exponent for all budgets. -/
theorem standard (ε : ℝ) (q : ℕ) : generalError ε (1/2) q = ε^(2*q+1) := by
  rw [generalError_eq_pow,show 1-2*(1/2:ℝ)*(1-ε) = ε by ring,pow_succ,mul_comm]

/-- The simple scheme of Section 2 is the deterministic active coin. -/
theorem simple (ε : ℝ) (q : ℕ) :
    generalError ε 1 q = ε * (2*ε-1)^(2*q) := by
  rw [generalError_eq_pow,show 1-2*1*(1-ε) = 2*ε-1 by ring]

/-- The algorithm is stationary in probability at either extreme data error. -/
theorem extreme (r : ℝ) (q : ℕ) :
    generalError 0 r q = 0 ∧ generalError 1 r q = 1 := by
  simp [generalError_eq_pow]

/-- Comparison of any two coins is equivalent to comparison of squared
amplitude rates under the stated nondegeneracy assumptions. -/
theorem strict (h : 0 < ε) (hq : 0 < q) :
    generalError ε r q < generalError ε s q ↔ factor ε r ^ 2 < factor ε s ^ 2 := by
  rw [rate,rate,mul_lt_mul_iff_right₀ h]
  constructor
  · intro hx
    exact lt_of_not_ge fun he => hx.not_ge (pow_le_pow_left₀ (sq_nonneg _) he _)
  · exact fun he => pow_lt_pow_left₀ he (sq_nonneg _) hq.ne'

/-- Equality and improvements can be compared without excluding the zero-gain case. -/
theorem weak (h : 0 < ε) (hq : 0 < q) :
    generalError ε r q ≤ generalError ε s q ↔ factor ε r ^ 2 ≤ factor ε s ^ 2 := by
  rw [← not_lt,strict h hq,not_lt]

/-- Any measured trial with a valid bias has a nonincreasing failure sequence. -/
theorem by_budget (he : ε ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Antitone (generalError ε r) := by
  have ha := mul_nonneg hr.1 (sub_nonneg.mpr he.2)
  have hb : r*(1-ε) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr he.2) hr.2).trans (sub_le_self _ he.1)
  have hu : factor ε r ^ 2 ≤ 1 := by
    rw [factor]
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hb)]
  intro i j hij
  rw [rate,rate]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sq_nonneg _) hu hij) he.1

/-- For a nontrivial joint target the repeated procedure drives the error to zero. -/
theorem tends_zero (ha : 0 < r*(1-ε)) (hb : r*(1-ε) < 1) :
    Filter.Tendsto (generalError ε r) Filter.atTop (nhds 0) := by
  have hs := Cost.contraction ha hb
  rw [← mul_assoc,← factor] at hs
  rw [funext (rate ε r)]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hs).const_mul ε

end Bias

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
