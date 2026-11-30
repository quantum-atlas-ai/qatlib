/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.NestedSearch98.RecursiveSearch
import Mathlib.Tactic.NormNum

/-!
# Constraint cut and nested-query regression

A constraint on the second variable becomes testable only after that
variable is assigned. A separate finite cut checks the marked mass from
two live sectors among three and the cost of two successive preparations.
-/

namespace QatlibTests.NestedSearchRegression

open Qatlib.Papers.NestedSearch98

/-- The second variable must be zero. -/
private def lastZero : LocalConstraint 2 2 where
  scope := {1}
  accepts := fun x => ∀ i, x i = 0

/-- The all-zero full assignment and its truncation both pass the available checks. -/
example : Admissible [lastZero] (truncate (by decide : 1 ≤ 2) (fun _ : Fin 2 => (0 : Fin 2))) := by
  apply admissible_truncate
  intro c hc
  simp only [List.mem_singleton] at hc
  subst c
  intro _ _
  rfl

/-- The second variable rejects the all-one assignment once the constraint becomes testable. -/
example : ¬ Admissible [lastZero] (fun _ : Fin 2 => (1 : Fin 2)) := by
  intro h
  have hscope : ∀ j ∈ lastZero.scope, j.val < 2 := fun j _ => j.isLt
  have hzero := h lastZero (by simp) hscope ⟨1, by decide⟩
  exact (by decide : (1 : Fin 2) ≠ 0) hzero

/-- Exactly two of the three admissible prefixes have descendant success one half. -/
example : preparedMass (Finset.univ : Finset (Fin 3)) 1
    (fun i => if i ∈ ({0, 1} : Finset (Fin 3)) then 1 / 2 else 0) = 1 / 3 := by
  rw [prepared_mass_of_equal_fibers _ _ (Finset.subset_univ _)]
  norm_num [Finset.card_insert_of_notMem]

/-- Two cuts charge 10 and 67 queries, including the inverse preparations. -/
example : nestedQueries 1 (fun i => ⟨0, i + 2, i + 1⟩) 1 = 10 ∧
    nestedQueries 1 (fun i => ⟨0, i + 2, i + 1⟩) 2 = 67 := by
  decide

end QatlibTests.NestedSearchRegression
