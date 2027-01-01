/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower bound on the frozen derivative variance

For arity at least two the top-scope coefficient reappears as a
nonconstant coefficient of the derivative. It cannot be removed by
centering. This proves a per-table floor even when clauses overlap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.MeanRule

open PredicateFour.CSPModel PredicateFour.Typicality Greedy Bonami

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
variable (Q : Predicate V) (j : V)

/-- For a realized table, the derivative-deviation cross moment is
the variance over uniformly frozen assignments. -/
theorem cross :
    (uniformExpect fun x => slope Q j x * deviation Q j x) =
      moment (deviation Q j) 2 := by
  have he (x : V → Bool) : slope Q j x * deviation Q j x =
      deviation Q j x ^ 2 + center Q j * deviation Q j x := by
    unfold deviation
    ring
  rw [funext he,uniformExpect_add,uniformExpect_smul,mean_zero,mul_zero,add_zero]
  rfl

/-- A single coefficient captures at most the full second moment. -/
theorem coefficient_sq (f : (V → Bool) → ℝ) (S : Finset V) :
    Walsh.coeff f S ^ 2 ≤ moment f 2 := by
  have he : moment (charFun S) 2 = 1 := by
    simp only [moment,sq,Walsh.mul_self,uniformExpect_const]
  exact (cauchy f (charFun S)).trans_eq (by rw [he,mul_one])

/-- One lower bound used in the proof of (6.14). -/
theorem top_bound (hj : j ∈ Q.scope) (h₂ : 2 ≤ Q.scope.card) :
    Walsh.coeff Q.val Q.scope ^ 2 ≤ moment (deviation Q j) 2 := by
  have hn : (Q.scope.erase j).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem hj]
    omega
  have h := coefficient_sq (deviation Q j) (Q.scope.erase j)
  rw [projection _ _ hn,ite_eq_right (Finset.notMem_erase _ _),Finset.insert_erase hj] at h
  exact h

variable (hb : ∀ x, Q.val x = 0 ∨ Q.val x = 1)
variable (hw : Q.scope.card ≤ k) (hj : j ∈ Q.scope) (h₂ : 2 ≤ Q.scope.card)
variable (ht : Walsh.coeff Q.val Q.scope ≠ 0)
include hb hw hj h₂ ht

/-- A pointwise-in-table variance floor that is exponential in k. -/
theorem variance_floor :
    1/(4:ℝ)^k ≤ uniformCube.expect (fun x => slope Q j x * deviation Q j x) := by
  rw [Partition.normalized,cross]
  exact (Walsh.square_floor Q hb hw ht).trans (top_bound Q j hj h₂)

end Qatlib.Papers.QAOACSP16.MainResults.MeanRule
