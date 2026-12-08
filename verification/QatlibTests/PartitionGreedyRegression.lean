module

import Qatlib.Concepts.CspApprox.PartitionGreedy.ScopeGain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Partition greedy on a Boolean parity clause

An equality predicate attains advantage one half when its second variable is fixed
and its first variable is greedy. When both variables are greedy, the clause is
inactive and stays at baseline. The finite moment bound is also exercised at a
positive scale.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open MeasureTheory
open Qatlib.Concepts.CspApprox.PartitionGreedy

namespace QatlibTests.PartitionGreedyRegression

/-- A binary equality predicate with uniform baseline one half. -/
private def parityClause : Clause (Fin 2) where
  scope := Finset.univ
  coeff S := if S = ∅ ∨ S = Finset.univ then 1 / 2 else 0

/-- The single parity clause is a triangle-free instance. -/
private theorem triangle_free : TriangleFree (fun _ : Unit => parityClause) := by
  constructor
  · intro a b h
    exact (h (Subsingleton.elim a b)).elim
  · intro a b _ h
    exact (h (Subsingleton.elim a b)).elim

/-- The first coordinate is the sole greedy variable in the parity clause. -/
private theorem parity_active :
    () ∈ activeClauses (fun _ : Unit => parityClause) ({0} : Finset (Fin 2)) 0 := by
  apply mem_active_clauses.mpr
  change Finset.univ ∩ {0} = ({0} : Finset (Fin 2))
  simp

/-- The active score is one half of the fixed coordinate's sign. -/
private theorem parity_score (x : Fin 2 → Bool) :
    greedyScore (fun _ : Unit => parityClause) {0} 0 x = bitSign (x 1) / 2 := by
  unfold greedyScore
  rw [Finset.sum_eq_single_of_mem () parity_active]
  · unfold Clause.derivative
    rw [Finset.sum_eq_single Finset.univ]
    · have h : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      norm_num [parityClause, h, div_eq_mul_inv, mul_comm]
    · intro S _ hS
      by_cases h : (0 : Fin 2) ∈ S
      · have hn : S ≠ ∅ := fun he => by simp [he] at h
        simp [parityClause, hS, hn, h]
      · simp [h]
    · simp [parityClause]
  · intro c _ hc
    exact (hc (Subsingleton.elim _ _)).elim

/-- With one fixed bit, midpoint threshold rounding is balanced on both coordinates. -/
private theorem parity_balance (j : Fin 2) :
    (∫ x, greedyMeans (fun _ : Unit => parityClause) {0} (fun _ => 0) (fun _ => 0)
      x j ∂fairBits (Fin 2)) = 0 := by
  have h (x : Fin 2 → Bool) :
      greedyMeans (fun _ : Unit => parityClause) {0} (fun _ => 0) (fun _ => 0)
        x j = bitSign (x 1) := by
    fin_cases j
    · change greedyMeans (fun _ : Unit => parityClause) {0} (fun _ => 0) (fun _ => 0)
        x (0 : Fin 2) = bitSign (x 1)
      rw [greedyMeans, ite_eq_left (Finset.mem_singleton_self (0 : Fin 2)), parity_score]
      cases x 1 <;> norm_num [centeredSign, bitSign]
    · have hj : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
      simp [greedyMeans, hj]
  simp_rw [h]
  exact integral_fair_sign 1

/-- One fixed bit and one greedy bit attain the maximum possible parity advantage. -/
private theorem parity_gain :
    expectedAdvantage (fun _ : Unit => parityClause) {0} (fun _ => 0) (fun _ => 0) = 1 / 2 := by
  rw [expected_advantage_eq _ triangle_free _ _ _ parity_balance]
  simp only [Finset.sum_singleton, parity_score, sub_zero, Fintype.card_unit, Nat.cast_one, div_one]
  have h (x : Fin 2 → Bool) : |bitSign (x 1) / 2| = 1 / 2 := by
    cases x 1 <;> norm_num [bitSign]
  simp_rw [h]
  simp

/-- A clause with two greedy variables is inactive and retains its uniform mean. -/
private theorem parity_inactive :
    (∫ x, parityClause.eval
      (greedyMeans (fun _ : Unit => parityClause) Finset.univ (fun _ => 0) (fun _ => 0) x)
      ∂fairBits (Fin 2)) = 1 / 2 := by
  have h (j : Fin 2) : () ∉ activeClauses (fun _ : Unit => parityClause) Finset.univ j := by
    fin_cases j <;> decide
  have hz (j : Fin 2) :
      (∫ x, greedyMeans (fun _ : Unit => parityClause) Finset.univ (fun _ => 0)
        (fun _ => 0) x j ∂fairBits (Fin 2)) = 0 := by
    have hEmpty : activeClauses (fun _ : Unit => parityClause) Finset.univ j = ∅ := by
      ext c
      cases c
      simpa using h j
    simp [greedyMeans, greedyScore, hEmpty, centeredSign]
  simpa [parityClause] using integral_inactive_clause triangle_free h (fun _ => 0) (fun _ => 0) hz

/-- Three parity predicates along a path, each on one of its three edges. -/
private def pathClauses (c : Fin 3) : Clause (Fin 4) :=
  let scope : Finset (Fin 4) := {c.castSucc, c.succ}
  ⟨scope, fun S => if S = ∅ ∨ S = scope then 1 / 2 else 0⟩

/-- The path has no scope triangle. -/
private theorem path_triangle_free : TriangleFree pathClauses := by
  unfold TriangleFree
  decide

/-- With both interior variables greedy, the center edge has two distinct nonempty
seed supports, each coming from one of the outer edges. -/
private theorem center_edge_disjoint :
    Disjoint (seedSupport pathClauses {1, 2} 1) (seedSupport pathClauses {1, 2} 2) ∧
      0 ∈ seedSupport pathClauses {1, 2} 1 ∧ 3 ∈ seedSupport pathClauses {1, 2} 2 := by
  have hinactive (j : Fin 4) : (1 : Fin 3) ∉ activeClauses pathClauses {1, 2} j := by
    fin_cases j <;> decide
  exact ⟨disjoint_seed_support_of_inactive path_triangle_free hinactive
    (by decide) (by decide) (by decide), by decide, by decide⟩

/-- The nonzero parity score satisfies the moment bound at scale one half. -/
private theorem parity_moment_bound :
    (1 : ℝ) / 8 ≤ ∫ x, |greedyScore (fun _ : Unit => parityClause) {0} 0 x|
      ∂fairBits (Fin 2) := by
  have h₂ (x : Fin 2 → Bool) :
      (greedyScore (fun _ : Unit => parityClause) {0} 0 x) ^ 2 = 1 / 4 := by
    rw [parity_score]
    cases x 1 <;> norm_num [bitSign]
  have h₄ (x : Fin 2 → Bool) :
      (greedyScore (fun _ : Unit => parityClause) {0} 0 x) ^ 4 = 1 / 16 := by
    rw [parity_score]
    cases x 1 <;> norm_num [bitSign]
  have h := scale_div_le_integral_abs_of_moments (fairBits (Fin 2))
    (greedyScore (fun _ : Unit => parityClause) {0} 0) (s := 1 / 2) (M := 1)
  convert h (by norm_num) le_rfl (by simp_rw [h₂]; norm_num) (by simp_rw [h₄]; norm_num) using 1
  norm_num

end QatlibTests.PartitionGreedyRegression
