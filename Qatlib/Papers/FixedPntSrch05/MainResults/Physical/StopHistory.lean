/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Continue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The law of every completed measurement history

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

/-- State of the branch whose first positive flag occurs at query j+1. -/
def halt (M : I → Bool) (ψ : QState I) (j : ℕ) := keep M true (live M ψ j)

/-- Probability of leaving the loop by a positive flag among the first q queries. -/
def exits (M : I → Bool) (ψ : QState I) (q : ℕ) :=
  ∑ j ∈ Finset.range q, total (halt M ψ j)

/-- The squared mass at positive depth includes every earlier rejection. -/
theorem survival (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    total (live M ψ (q+1)) = mass M false ψ * (gain M ψ ^ 2) ^ q := by
  rw [next_live,advance,preserved (diffuse_unitary h),rejection M h,scale]
  rw [← pow_mul,← pow_mul,Nat.mul_comm q 2, mul_comm]
  rfl

/-- The stops and the last continuing branch form an exhaustive instrument. -/
theorem exhaustive (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    exits M ψ q + total (live M ψ q) = 1 := by
  induction q with
  | zero => simpa [exits,live] using (show total ψ = 1 from h)
  | succ q ih =>
    have hc := conserve M h (live M ψ q)
    rw [exits,Finset.sum_range_succ,next_live]
    change exits M ψ q + mass M true (live M ψ q) + total (advance M ψ _) = _
    linarith only [ih,hc]

/-- The first positive flag is distributed according to the initial joint marked mass. -/
theorem first_stop (M : I → Bool) (ψ : QState I) :
    total (halt M ψ 0) = mass M true ψ := rfl

/-- Successive differences of the survival probabilities give the unconditional
mass of each later stop. The statement includes zero and unit marked mass. -/
theorem later_stop (M : I → Bool) (h : Normalized ψ) (j : ℕ) :
    total (halt M ψ (j+1)) =
      mass M false ψ * (1 - gain M ψ ^ 2) * (gain M ψ ^ 2)^j := by
  have hc := conserve M h (live M ψ (j+1))
  rw [← next_live,survival M h,survival M h,pow_succ] at hc
  change mass M true (live M ψ (j+1)) = _
  linarith only [hc]

/-- The loop never exits on an unmarked basis component. -/
theorem halt_support (M : I → Bool) (ψ : QState I) (j : ℕ) (i : I)
    (hi : M i = false) : halt M ψ j i = 0 := by
  simp [halt,keep,hi]

/-- After a given query budget the entire failure amplitude is the signed power
of the rejection gain on the original unmarked part. -/
theorem live_miss (M : I → Bool) (h : Normalized ψ) (q : ℕ) (i : I)
    (hi : M i = false) :
    live M ψ q i = ((gain M ψ ^ q : ℝ) : ℂ) * ψ i := by
  simpa [keep,hi] using congrFun (rejection M h q) i

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
