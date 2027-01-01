/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Progress over an entire adaptive measurement tree

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Progress
variable {n d : ℕ}

/-- A measurement outcome records the original arity and label. -/
def record (r : Reader n) {s : ℕ} (i : Fin s) : Reader n :=
  fun b w => r b ((s,i.val)::w)

/-- Coherence at the root is bounded by the measured success and
expected query costs. Different inputs may reach different subsets
of branches, with arbitrarily different stopping costs. -/
theorem adaptive (S : Finset (Fin n)) {O : Fin n → Operator d}
    (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ) (hf : OneCall O)
    {P : VariableKrausCircuit d} (hp : variableKrausWellFormed P)
    (A : Fin n → Operator d) (r : Reader n) {t : ℝ} (ht : 0<t) :
    coherence S A ≤ ∑ x ∈ S, budget S.card t (O x) P (A x) r x := by
  induction P generalizing A r with
  | halt b =>
    simp only [halt]
    exact terminal S A (r b []) ht
  | step c P ih =>
    cases c with
    | gate G =>
      simp only [known hp.1]
      rw [← coherent_gate hp.1 S A]
      exact ih hp.2 (fun x => G*A x) r
    | query =>
      apply (hf S A).trans
      apply (add_le_add (ih hp (fun x => O x*A x) r) le_rfl).trans_eq
      rw [total,Finset.mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => (oracle (P := P) (ho x) hp S.card t (A x) r x).symm
  | instrument s K next ih =>
    simp only [read hp.1]
    rw [← coherent_split hp.1 S A,sum_comm (s := S)]
    exact sum_le_sum fun i _ => ih i (hp.2 i) (fun x => K i*A x) (record r i)

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
