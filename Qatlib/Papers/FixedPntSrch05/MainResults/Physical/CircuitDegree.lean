/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.OracleProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Output error of an arbitrary finite query circuit

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
An independent bound for the query model used here. The cited lower bound in
reference [6] of v1 is attributed separately by the authors.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
variable [DecidableEq I] {u v : Finset I → ℂ}

namespace Degree

variable [Fintype J]

/-- The degree grows by at most one on each paid step of an arbitrary word. -/
theorem propagate (w : List (Instruction I J)) {x : Finset I → QState J}
    (hx : ∀ y, (fun T => x T y) ∈ level I n) (j : J) :
    (fun T => execute T w (x T) j) ∈ level I (cost w+n) := by
  induction w generalizing x n with
  | nil => simpa only [execute,cost,zero_add] using hx j
  | cons c w ih =>
    have ht := ih (x:=fun T => gate T c *ᵥ x T) (action c hx)
    rw [cost,add_comm (fee c),add_assoc]
    exact ht

/-- In particular, work bits and input states need only be independent of
the subset. They need not be uniform superpositions. -/
theorem amplitude (w : List (Instruction I J)) (v : QState J) (j : J) :
    (fun T => execute T w v j) ∈ level I (cost w) := by
  simpa only [add_zero] using propagate w (x:=fun _ => v)
    (n:=0) (fun y => constant (v y) _) j

/-- A final basis measurement outputs one item per basis index. -/
def failure (out : J → I) (w : List (Instruction I J)) (v : QState J) (T : Finset I) :=
  ∑ j, if out j ∈ T then ‖execute T w v j‖^2 else 0

/-- The error polynomial has degree at most 2q+1. The extra degree comes
from checking membership of the returned label. -/
theorem error_degree (out : J → I) (w : List (Instruction I J)) (v : QState J)
    (hq : cost w ≤ q) :
    (fun T => (failure out w v T : ℂ)) ∈ level I (2*q+1) := by
  let g (j : J) (T : Finset I) : ℂ :=
    ((if out j ∈ T then ‖execute T w v j‖^2 else 0 : ℝ) : ℂ)
  have he : (fun T => (failure out w v T : ℂ)) = ∑ j, g j := by
    funext T
    simp only [failure,Complex.ofReal_sum,Finset.sum_apply,g]
  rw [he]
  refine promote (show 2*cost w+1 ≤ 2*q+1 by omega) ?_
  exact Submodule.sum_mem _ fun j _ => unmarked (out j) (amplitude w v j)

/-- Physical programs have normalized output on every database if each
step is unitary and the input is normalized. -/
theorem valid [DecidableEq J] {w : List (Instruction I J)} {v : QState J} (h : Normalized v)
    (hu : ∀ c ∈ w, ∀ S : Finset I, gate S c ∈ unitaryGroup J ℂ) (T : Finset I) :
    Normalized (execute T w v) := by
  induction w generalizing v with
  | nil => exact h
  | cons c w ih =>
    simp only [List.forall_mem_cons] at hu
    exact ih (normalized_applyGate (hu.1 T) h) hu.2

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
