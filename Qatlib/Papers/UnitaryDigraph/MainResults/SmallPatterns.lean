/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnitaryDigraph.MainResults.NoGo.Proposition2
public import Qatlib.Papers.UnitaryDigraph.MainResults.NoGo.Proposition1
public import Qatlib.Papers.UnitaryDigraph.MainResults.Complete
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The small paths and cycles of the unitary support problem

The two-vertex bidirected path and the four-vertex bidirected cycle have
neither sources nor sinks. Both support unitaries, giving nonempty exceptions
to Propositions 1 and 2 of [Severini2003]. For the four-cycle, each parity
class of rows sees the opposite parity class of columns.
-/

set_option autoImplicit false
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs.Digraph
open Qatlib.Papers.UnitaryDigraph.MainResults.Quadrangular
open Qatlib.Papers.UnitaryDigraph.MainResults.Complete
open Qatlib.Papers.UnitaryDigraph.MainResults.NoGo
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.UnitaryDigraph.MainResults.SmallPatterns

private theorem empty_support (D : Digraph (Fin 0)) : IsUnitaryDigraph D :=
  ⟨1, one_mem _, fun i => Fin.elim0 i⟩

private theorem unitary_of_complete {n : ℕ} (hn : 0 < n) (D : Digraph (Fin n))
    (h : ∀ i j, D.Adj i j) : IsUnitaryDigraph D := by
  obtain ⟨U,hU,hp⟩ := lemma3 n hn
  exact ⟨U,hU,fun i j => ⟨fun _ => h i j, fun _ => (hp i j).mpr trivial⟩⟩

/-- The printed two-vertex bidirected path has the swap matrix as its support witness. -/
theorem two_vertex_path_unitary : IsUnitaryDigraph (nPath 2) := by
  let flip := Equiv.swap (0 : Fin 2) 1
  refine ⟨permMatrix flip, permMatrix_unitary (Equiv.swap_apply_self _ _), ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [permMatrix, flip, nPath, Equiv.swap_apply_def]

/-- Complete finite-size classification of the bidirected path. -/
theorem path_unitary_iff (n : ℕ) : IsUnitaryDigraph (nPath n) ↔ n = 0 ∨ n = 2 := by
  constructor
  · intro hu
    by_contra! h
    by_cases hn : n = 1
    · subst n
      obtain ⟨j,hj⟩ := outNbrs_nonempty_of_isUnitaryDigraph _ hu 0
      have hbad := mem_outNbrs.mp hj
      fin_cases j
      exact (by decide : ¬(0 + 1 = 0 ∨ 0 + 1 = 0)) hbad
    · exact nPath_not_unitary (by omega) hu
  · rintro (rfl | rfl)
    · exact empty_support _
    · exact two_vertex_path_unitary

/-- A path with every loop supports a unitary at sizes zero, one, and two only. -/
theorem looped_path_unitary_iff (n : ℕ) : IsUnitaryDigraph (nPathLoops n) ↔ n ≤ 2 := by
  constructor
  · intro hu
    by_contra! h
    exact nPathLoops_not_unitary h hu
  · intro h
    have hsmall : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hsmall with rfl | rfl | rfl
    · exact empty_support _
    · apply unitary_of_complete (by decide)
      intro i j
      change i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val
      fin_cases i
      fin_cases j
      decide
    · apply unitary_of_complete (by decide)
      intro i j
      change i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val
      fin_cases i <;> fin_cases j <;> decide

/-- The bidirected four-cycle is realized by balanced complete two-by-two blocks. -/
theorem four_cycle_unitary : IsUnitaryDigraph (nCycle 4) := by
  let row := fun i : Fin 4 => decide (i.val % 2 = 1)
  let col := fun i : Fin 4 => !(row i)
  apply isUnitaryDigraph_of_fiber_complete _ row col
  · intro i j
    change ((i.val+1)%4=j.val ∨ (j.val+1)%4=i.val) ↔ row i = col j
    fin_cases i <;> fin_cases j <;> decide
  · intro b
    simp only [Nat.card_eq_fintype_card]
    cases b <;> decide

private theorem three_cycle_not_unitary : ¬ IsUnitaryDigraph (nCycle 3) := by
  intro hu
  have h := outQuadrangular_of_isUnitaryDigraph _ hu 0 1 (by decide)
  have he : (nCycle 3).outNbrs 0 ∩ (nCycle 3).outNbrs 1 = {(2 : Fin 3)} := by
    ext x
    simp only [Set.mem_inter_iff, mem_outNbrs, Set.mem_singleton_iff, nCycle]
    fin_cases x <;> decide
  rw [he, Set.ncard_singleton] at h
  exact h rfl

/-- With cyclic-successor adjacency, the ordinary bidirected cycle supports a
unitary at sizes one, two, and four, as well as for the empty index type. -/
theorem cycle_unitary_iff (n : ℕ) : IsUnitaryDigraph (nCycle n) ↔ n ≤ 2 ∨ n = 4 := by
  constructor
  · intro hu
    by_contra! h
    by_cases hn : n = 3
    · subst n
      exact three_cycle_not_unitary hu
    · exact nCycle_not_unitary (by omega) hu
  · intro h
    rcases h with h | rfl
    · have hsmall : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hsmall with rfl | rfl | rfl
      · exact empty_support _
      · apply unitary_of_complete (by decide)
        intro i j
        change (i.val+1)%1=j.val ∨ (j.val+1)%1=i.val
        fin_cases i
        fin_cases j
        decide
      · obtain ⟨U,hU,hp⟩ := two_vertex_path_unitary
        refine ⟨U,hU,fun i j => (hp i j).trans ?_⟩
        change (i.val+1=j.val ∨ j.val+1=i.val) ↔ ((i.val+1)%2=j.val ∨ (j.val+1)%2=i.val)
        fin_cases i <;> fin_cases j <;> decide
    · exact four_cycle_unitary

end Qatlib.Papers.UnitaryDigraph.MainResults.SmallPatterns
