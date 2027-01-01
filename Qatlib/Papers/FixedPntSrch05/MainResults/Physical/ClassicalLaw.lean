/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ClassicalDraws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Error and actual test count of the classical comparison program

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
variable [Fintype I] {ψ : QState I}

/-- Failure indicator of the sample returned after at most q tests. -/
def lost (M : I → Bool) (q : ℕ) (s : Fin (q+1) → I) : ℝ :=
  if M (run M q s).1 = false then 1 else 0

/-- The independently drawn untested last element contributes the extra
factor of ε to the classical failure probability. -/
theorem classical_error (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    average ψ (q+1) (lost M q) = mass M false ψ ^ (q+1) := by
  induction q with
  | zero =>
    rw [split_draw,pow_one,mass_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hx : M x <;> simp [lost,run,hx,constant h]
  | succ q ih =>
    rw [split_draw,pow_succ,← ih,mul_comm _ (mass M false ψ),mass_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hx : M x <;> simp [lost,run,hx,constant h]
    exact Or.inl rfl

/-- Cost of the actual tests paid by each sampled sequence. -/
def paid (M : I → Bool) (q : ℕ) (s : Fin (q+1) → I) : ℝ := (run M q s).2

/-- The expected cost counts only the tested prefix, with no fee for the
untested final return. -/
theorem classical_calls (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    average ψ (q+1) (paid M q) = series (mass M false ψ) q := by
  induction q with
  | zero =>
    rw [show paid M 0 = fun _ => 0 by funext s; simp [paid,run],constant h,empty]
  | succ q ih =>
    rw [split_draw,front,← ih,mass_sum,Finset.sum_mul]
    conv_rhs => lhs; rw [← bornProb_sum_eq_one h]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hx : M x
    · simp only [paid,run,Fin.cons_zero,hx,Fin.tail_cons,Bool.false_eq_true,ite_false,
        Nat.cast_add,Nat.cast_one,ite_true]
      rw [add_charge h]
      unfold paid
      ring
    · simp [paid,run,hx,constant h]

/-- At the matched 2q budget, this is the weighted expression of Equation
(10), including ε=1 where a geometric quotient cannot be substituted. -/
theorem old_classical (ε : ℝ) (q : ℕ) :
    series ε (2*q) = classicalQueries ε q := by
  by_cases h : ε = 1
  · subst ε
    simp [fails,classicalQueries]
  · rw [quotient h,classical_queries_eq _ h]

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
