/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.OperationCount
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.GeometricPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expected query count for a general bias and for the balanced ancilla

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

namespace Cost

open AverageQueries

/-- At a positive budget n+1, a is the initial joint target probability. -/
def priceAt (a : ℝ) (n : ℕ) := 1 + (1-a) * series ((1-2*a)^2) n

/-- The balanced algorithm at a budget n+1. -/
def balanced (ε : ℝ) (n : ℕ) := 1 + series ε (2*n)/2

/-- Identity between the paired and unpaired geometric series. -/
theorem half_price (ε : ℝ) (n : ℕ) :
    priceAt ((1-ε)/2) n = balanced ε n := by
  rw [priceAt,balanced,pairs,show 1-2*((1-ε)/2) = ε by ring]
  ring

/-- For a non-unit error this gives exactly the quotient in Equation (9). -/
theorem eq_nine (h : ε ≠ 1) (n : ℕ) :
    balanced ε n = 1 + (1-ε^(2*n))/(2*(1-ε)) := by
  rw [balanced,quotient h]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

/-- The polynomial expression agrees with the existing weighted-sum declaration
on the entire closed probability interval. -/
theorem weighted (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (n : ℕ) :
    balanced ε n = avgQueriesN ε n := by
  rcases h₁.eq_or_lt with rfl | h
  · simp [balanced,fails,avgQueriesN]
    ring
  · rw [eq_nine h.ne,avgQueriesN_eq _ h₀ h,pow_mul]

variable [Fintype I] [DecidableEq I] {ψ : QState I}

/-- Full expectation in the query oracle model, including the terminal branch. -/
theorem calls_eq (M : I → Bool) (h : Normalized ψ) (n : ℕ) :
    calls M ψ (n+1) = priceAt (mass M true ψ) n := by
  rw [tails M h,Finset.sum_range_succ',priceAt,series,Finset.mul_sum]
  have h₀ : total (live M ψ 0) = 1 := h
  simp only [survival M h,missed M h,gain,h₀]
  exact add_comm _ _

/-- The bias enters the stopping law through the product rf. -/
theorem tilted_calls (M : I → Bool) (h : Normalized ψ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    calls (select M) (joint (coin r) ψ) (n+1) = priceAt (r * mass M true ψ) n := by
  rw [calls_eq _ (normalized (coin_unit hr) h),fraction,active hr.1]

/-- The average of the measured histories realizes the balanced price. -/
theorem balanced_calls (M : I → Bool) (h : Normalized ψ) (n : ℕ) :
    calls (select M) (joint (coin (1/2)) ψ) (n+1) = balanced (mass M false ψ) n := by
  rw [calls_eq _ (normalized half_coin.1 h),half_joint M h,half_price]

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
