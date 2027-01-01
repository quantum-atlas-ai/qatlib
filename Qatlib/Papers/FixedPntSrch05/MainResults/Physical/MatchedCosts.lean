/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ClassicalLaw
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CrossoverRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison of the two actual programs at equal failure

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

variable [Fintype I] [DecidableEq I] {ψ : QState I}

/-- The budgets q and 2q give the same unconditional error exactly. -/
theorem equal_error (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    result M false (coin (1/2)) ψ q = average ψ (2*q+1) (lost M (2*q)) := by
  rw [odd_error M h,classical_error M h]

/-- Expected cost of the balanced algorithm and the classical sample program
at their respective budgets of n+1 and twice that many tests. -/
theorem measured_pair (M : I → Bool) (h : Normalized ψ) (n : ℕ) :
    calls (select M) (joint (coin (1/2)) ψ) (n+1) = balanced (mass M false ψ) n ∧
    average ψ (2*(n+1)+1) (paid M (2*(n+1))) = rival (mass M false ψ) n :=
  ⟨balanced_calls M h n,classical_calls M h _⟩

/-- The expected saving in the measured experiment is real exactly under
the two stated conditions. -/
theorem early (M : I → Bool) (h : Normalized ψ) (n : ℕ) :
    calls (select M) (joint (coin (1/2)) ψ) (n+1) < ((n+1:ℕ):ℝ) ↔
      1 < n+1 ∧ 0 < mass M true ψ := by
  have hl := mass_nonneg M true ψ
  have hu : mass M false ψ ≤ 1 := by rw [missed M h]; linarith
  rw [balanced_calls M h,Nat.cast_add,Nat.cast_one,budget_iff (mass_nonneg _ _ _) hu,
    Nat.lt_add_one_iff,complement M h,sub_pos]
  constructor <;> rintro ⟨hh,ht⟩ <;> exact ⟨by omega,ht⟩

/-- For q=n+2 the crossover criterion applies to the expected actual costs
without a final query in either algorithm. -/
theorem choice (M : I → Bool) (h : Normalized ψ) (n : ℕ) :
    calls (select M) (joint (coin (1/2)) ψ) (n+2) <
      average ψ (2*(n+2)+1) (paid M (2*(n+2))) ↔ crossover n < mass M false ψ := by
  rw [(measured_pair M h (n+1)).1,(measured_pair M h (n+1)).2]
  exact better (mass_nonneg _ _ _) n

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
