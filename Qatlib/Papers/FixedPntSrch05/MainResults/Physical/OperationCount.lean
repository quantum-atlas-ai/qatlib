/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.VerifiedAnswer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expected calls and reflections from the measured stopping histories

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

/-- Charge j+1 calls if the first positive flag occurs there and the entire
budget if there is no positive flag. No test follows the last data readout. -/
def calls (M : I → Bool) (ψ : QState I) (q : ℕ) :=
  (∑ j ∈ Finset.range q, ((j:ℝ)+1) * total (halt M ψ j)) +
    (q:ℝ) * total (live M ψ q)

/-- A positive flag suppresses just the last reflection. -/
def reflections (M : I → Bool) (ψ : QState I) (q : ℕ) :=
  (∑ j ∈ Finset.range q, (j:ℝ) * total (halt M ψ j)) +
    (q:ℝ) * total (live M ψ q)

/-- A verified answer saves precisely one reflection. -/
theorem saving (M : I → Bool) (ψ : QState I) (q : ℕ) :
    reflections M ψ q + exits M ψ q = calls M ψ q := by
  simp only [reflections,calls,exits,add_mul,one_mul,Finset.sum_add_distrib]
  ring

/-- Adding one more allowed call costs exactly the probability that all
earlier measurements were negative. -/
theorem increment (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    calls M ψ (q+1) = calls M ψ q + total (live M ψ q) := by
  have hs : total (halt M ψ q) + total (live M ψ (q+1)) = total (live M ψ q) := by
    rw [next_live,add_comm]
    exact conserve M h (live M ψ q)
  rw [calls,Finset.sum_range_succ,calls,Nat.cast_add,Nat.cast_one]
  linear_combination ((q:ℝ)+1)*hs

/-- Tail-sum formula for the actual cost of the measured procedure. -/
theorem tails (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    calls M ψ q = ∑ j ∈ Finset.range q, total (live M ψ j) := by
  induction q with
  | zero => simp [calls]
  | succ q ih => rw [increment M h,ih,Finset.sum_range_succ]

/-- The cost can never exceed the budget, including at both probability endpoints. -/
theorem within (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    calls M ψ q ≤ (q:ℝ) := by
  rw [tails M h]
  calc
    _ ≤ ∑ _j ∈ Finset.range q, (1:ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hx : 0 ≤ exits M ψ j :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith only [hx,exhaustive M h j]
    _ = _ := by simp

/-- Each saved call corresponds to one of the earlier verified exits. -/
theorem slack (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    (q:ℝ) - calls M ψ q = ∑ j ∈ Finset.range q, exits M ψ j := by
  rw [tails M h,sub_eq_iff_eq_add,← Finset.sum_add_distrib]
  simp [exhaustive M h]

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
