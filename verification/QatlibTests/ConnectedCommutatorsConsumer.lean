/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TrotterError19.MainResults.ConnectedCommutators
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.TrotterError19

private def chainSites (i : Fin 3) : Finset ℕ := ![{0, 1}, {1, 2}, {2, 3}] i

private def swap : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

private def projector : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]

private def matrices (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := ![swap, projector, swap] i

/-- Disjoint site labels are the two endpoints, which carry the same matrix. -/
private theorem matrices_commute_of_disjoint (i j : Fin 3)
    (hd : Disjoint (chainSites i) (chainSites j)) : Commute (matrices i) (matrices j) := by
  fin_cases i <;> fin_cases j
  all_goals first | exact Commute.refl _ | exact ((show ¬ _ by decide) hd).elim

example : (commutatorSites chainSites 0 [2, 1]).card = 4 := by decide

example : commutatorConnected chainSites 0 [2, 1] ∧
    (commutatorSites chainSites 0 [2, 1]).card ≤ 2 + 2 * (2 - 1) := by
  have hentry : rightNested matrices 0 [2, 1] 0 0 = -2 := by decide
  have hnonzero : rightNested matrices 0 [2, 1] ≠ 0 := by
    intro hz
    rw [hz] at hentry
    norm_num at hentry
  have hconnected := connected_of_rightNested_ne_zero matrices chainSites
    matrices_commute_of_disjoint 0 [2, 1] hnonzero
  exact ⟨hconnected, commutator_sites_card_le chainSites 2 (by decide) 0 [2, 1] hconnected⟩

example : rightNested matrices 0 [1, 2] = 0 := by
  by_contra hnonzero
  have hconnected := connected_of_rightNested_ne_zero matrices chainSites
    matrices_commute_of_disjoint 0 [1, 2] hnonzero
  have hdisjoint : Disjoint (chainSites 2) (chainSites 0) := by decide
  exact hconnected.2.1 hdisjoint
