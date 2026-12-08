/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnitaryDigraph.MainResults.DisconnectedPattern
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The unitary obstruction for a disconnected strongly quadrangular graph

Severini and Szöllősi's [Corollary 3.7, (12)](https://arxiv.org/pdf/0709.3651v2)
supplies two forbidden supports. In either support, orthogonality to the first two columns
would make columns three and four proportional. The disjoint edge and the transpose block
do not contribute to these inner products. This contradicts the literal implication in
[Severini2003], Remark 6. The specular hypothesis in Theorem 1 fails for these graphs.
-/

set_option autoImplicit false
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs

namespace Qatlib.Papers.UnitaryDigraph.MainResults.DisconnectedPattern

/-- Two entries in each of two orthogonal columns acquire the same proportionality factor. -/
private theorem proportional {a b x y c d : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hx : a*x + b*c = 0) (hy : a*y + b*d = 0) : y = x*(d/c) := by
  rw [← mul_div_assoc, eq_div_iff hc]
  apply mul_left_cancel₀ ha
  linear_combination c*hy - d*hx

/-- Expand a six-coordinate sum in the order of the printed matrix and the disjoint edge. -/
private theorem sum_six (f : Fin 6 → ℂ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp [Fin.sum_univ_succ]

/-- Neither of the two twelve-vertex graphs supports a complex unitary matrix. -/
theorem no_unitary (extra : Bool) : ¬ IsUnitaryDigraph (graph extra) := by
  classical
  rintro ⟨U,hU,pat⟩
  let A (i j : Fin 6) := U (.inl i) (.inr j)
  have zero {i j : Fin 6} (h : block extra i j = false) : A i j = 0 := by
    by_contra hn
    have hb : block extra i j = true := (pat (.inl i) (.inr j)).mp hn
    simp [h] at hb
  have nz {i j : Fin 6} (h : block extra i j = true) : A i j ≠ 0 :=
    (pat (.inl i) (.inr j)).mpr h
  have same (i j : Fin 6) : U (.inr i) (.inr j) = 0 := by
    by_contra hn
    exact (pat (.inr i) (.inr j)).mp hn
  have orth (i j : Fin 6) :
      ∑ k, star (A k i) * A k j = (if i = j then 1 else 0) := by
    have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').mp hU) (.inr i)) (.inr j)
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fintype.sum_sum_type, A, same] using h
  have z01 : A 0 1 = 0 := zero (by cases extra <;> decide)
  have z10 : A 1 0 = 0 := zero (by cases extra <;> decide)
  have absent : ∀ i j : Fin 6, 3 ≤ i → (j = 2 ∨ j = 3) → block extra i j = false := by
    cases extra <;> decide
  have pairs (j : Fin 6) (hj : j = 2 ∨ j = 3) :
      star (A 0 0) * A 0 j + star (A 2 0) * A 2 j = 0 ∧
      star (A 1 1) * A 1 j + star (A 2 1) * A 2 j = 0 := by
    have z3 := zero (absent 3 j (by decide) hj)
    have z4 := zero (absent 4 j (by decide) hj)
    have z5 := zero (absent 5 j (by decide) hj)
    have n0 : (0 : Fin 6) ≠ j := by rcases hj with rfl | rfl <;> decide
    have n1 : (1 : Fin 6) ≠ j := by rcases hj with rfl | rfl <;> decide
    constructor
    · simpa [sum_six,z3,z4,z5,z10,n0] using orth 0 j
    · simpa [sum_six,z3,z4,z5,z01,n1] using orth 1 j
  have h2 := pairs 2 (Or.inl rfl)
  have h3 := pairs 3 (Or.inr rfl)
  have nz22 : A 2 2 ≠ 0 := nz (by cases extra <;> decide)
  have nz23 : A 2 3 ≠ 0 := nz (by cases extra <;> decide)
  let t := A 2 3 / A 2 2
  have hp (i : Fin 6) : A i 3 = A i 2 * t := by
    have h00 : A 0 0 ≠ 0 := nz (by cases extra <;> decide)
    have h11 : A 1 1 ≠ 0 := nz (by cases extra <;> decide)
    by_cases hi : 3 ≤ i
    · rw [zero (absent i 3 hi (Or.inr rfl)),zero (absent i 2 hi (Or.inl rfl)),zero_mul]
    · fin_cases i
      · exact proportional (star_ne_zero.mpr h00) nz22 h2.1 h3.1
      · exact proportional (star_ne_zero.mpr h11) nz22 h2.2 h3.2
      · dsimp [t]; field_simp
      all_goals exact (hi (by decide)).elim
  have contra : (0 : ℂ) = t := calc
    0 = ∑ k, star (A k 2) * A k 3 := by simpa using (orth 2 3).symm
    _ = (∑ k, star (A k 2) * A k 2) * t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [hp, mul_assoc]
    _ = t := by rw [orth]; simp
  exact (div_ne_zero nz23 nz22) contra.symm

/-- Identity relabeling witnesses a literal counterexample to Remark 6 for either matrix. -/
theorem remark_six_counterexample (extra : Bool) :
    PermEquivalentTo (graph extra) (graph extra) ∧
    (∀ x y, (graph extra).Adj x y ↔ (graph extra).Adj y x) ∧
    (∀ x, ¬ (graph extra).Adj x x) ∧
    (∀ v, ∃ w, (graph extra).Adj v w ∧ (graph extra).Adj w v) ∧
    ¬ StronglyConnected (graph extra) ∧
    OutStronglyQuadrangular (graph extra) ∧ InStronglyQuadrangular (graph extra) ∧
    StronglyQuadrangular (graph extra) ∧ ¬ Specular (graph extra) ∧ ¬ IsUnitaryDigraph (graph extra) :=
  ⟨⟨Equiv.refl _,Equiv.refl _,fun _ _ => Iff.rfl⟩,symmetric extra,loopless extra,incident extra,
    disconnected extra,outgoing_sq extra,incoming_sq extra,strongly_quadrangular extra,not_specular extra,
    no_unitary extra⟩

end Qatlib.Papers.UnitaryDigraph.MainResults.DisconnectedPattern
