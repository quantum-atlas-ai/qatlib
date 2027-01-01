/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CoherentLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scheduled number of controlled calls is independent of later readout

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I C : Type} {q n : ℕ}

namespace Deferred

/-- Steps in execution order, with no data-dependent exit. -/
def schedule (q : ℕ) : ℕ → List (Fin q)
  | 0 => []
  | n+1 => if h : n < q then schedule q n ++ [⟨n,h⟩] else schedule q n

/-- Each step is present once. -/
theorem indices (hn : n ≤ q) : (schedule q n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < q := hn
    rw [schedule,dite_eq_left h,List.map_append,ih h.le,List.range_succ]
    rfl

/-- Every shot in the fully deferred circuit schedules q membership probes. -/
theorem scheduled (q : ℕ) : (schedule q q).length = q := by
  simpa using congrArg List.length (indices (le_refl q))

variable [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]

/-- Apply one probe and its controlled diffusion to an accumulated circuit. -/
def append (R : Record q C) (M : I → Bool) (ψ : QState I)
    (U : Matrix (C × I) (C × I) ℂ) (k : Fin q) :=
  reflectIf R k ψ * (probe R k M * U)

/-- The counted schedule evaluates to the very unitary whose terminal
measurement realizes the odd-power guarantee. -/
theorem counted (R : Record q C) (M : I → Bool) (ψ : QState I) (n : ℕ) :
    (schedule q n).foldl (append R M ψ) 1 = circuit R M ψ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < q
    · rw [circuit,dite_eq_left hn,schedule,dite_eq_left hn,List.foldl_append,ih]
      simp [append,step,Matrix.mul_assoc]
    · simpa [schedule,circuit,hn] using ih

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
