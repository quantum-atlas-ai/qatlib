/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TimeSpaceDet16.CoverReduction.ParityCover
import Qatlib.Papers.TimeSpaceDet16.OracleAccess.WeightedIndexErasure

/-! Strict consumers on a triangle with a pendant vertex and a nonuniform two-neighbor state. -/

namespace QatlibTests.TimeSpaceDetParityAndErasure

open SimpleGraph
open Qatlib.Papers.TimeSpaceDet16.CoverReduction.ParityCover
open Qatlib.Papers.TimeSpaceDet16.OracleAccess.WeightedIndexErasure

/-- A triangle on vertices zero, one and two, and a pendant edge from three to zero. -/
private def triangleWithTail : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ((u ≠ 3 ∧ v ≠ 3) ∨ u = 0 ∨ v = 0)
  symm := ⟨by intro u v h; exact ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

/-- Adjacency in the four-vertex test graph is decidable by its defining formula. -/
private instance : DecidableRel triangleWithTail.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u ≠ 3 ∧ v ≠ 3) ∨ u = 0 ∨ v = 0)))

/-- Traverse all three edges of the triangle from vertex zero. -/
private def triangle : triangleWithTail.Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))

/-- The displayed walk is a simple cycle. -/
private theorem triangle_is_cycle : triangle.IsCycle := by
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [Walk.isPath_def]
    change ([1, 2, 0] : List (Fin 4)).Nodup
    decide
  · decide

example : ∃ q : (parityCover triangleWithTail).Walk (0, 0) (0, 1),
    q.IsPath ∧ q.length ≤ 3 :=
  parity_cover_path_length_le_of_odd_cycle triangle triangle_is_cycle (by decide)

example : (parityCover triangleWithTail).Reachable (3, 0) (3, 1) := by
  apply (parity_cover_switch_iff_odd_cycle 3).mpr
  exact ⟨0, triangle, ⟨.cons (by decide) .nil⟩, triangle_is_cycle, by decide⟩

example : ∃ q : (parityCover triangleWithTail).Walk (3, 0) (1, 0), q.length = 2 := by
  apply (parity_cover_walk_iff 3 1 0 0 2).mpr
  exact ⟨⟨.cons (v := 0) (by decide) (.cons (by decide) .nil), rfl⟩, by decide⟩

example : ¬ ∃ q : (parityCover triangleWithTail).Walk (3, 0) (1, 1), q.length = 2 := by
  intro h
  have hs := ((parity_cover_walk_iff 3 1 0 1 2).mp h).2
  exact (by decide : (1 : ZMod 2) ≠ 0 + (2 : ZMod 2)) hs

/-- Unequal nonzero amplitudes, normalized by the Pythagorean triple with hypotenuse five. -/
private noncomputable def weights : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i => if i = 0 then ((3 / 5 : ℝ) : ℂ) else ((4 / 5 : ℝ) : ℂ)

/-- The two amplitudes have unit Euclidean norm. -/
private theorem norm_weights : ‖weights‖ = 1 := by
  have h : ‖weights‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [weights, PiLp.toLp_apply, Complex.norm_real]
  nlinarith [norm_nonneg weights]

example :
    ‖contractIndex (uniformIndex (Fin 2)) (taggedState (Equiv.swap 0 1) weights)‖ ^ 2 =
      (1 / 2 : ℝ) := by
  simpa using (uniform_index_erasure (Equiv.swap 0 1) weights norm_weights).2.2

example : contractIndex weights (taggedState (Equiv.swap 0 1) weights) 1 =
    ((9 / 25 : ℝ) : ℂ) := by
  have h := contract_tagged_state (Equiv.swap 0 1) weights weights 0
  rw [Equiv.swap_apply_left] at h
  norm_num [weights, PiLp.toLp_apply, ← Complex.ofReal_mul] at h ⊢
  exact h

#print axioms parity_cover_walk_iff
#print axioms parity_cover_switch_iff_odd_cycle
#print axioms parity_cover_path_length_le_of_odd_cycle
#print axioms contract_tagged_state
#print axioms uniform_index_erasure

end QatlibTests.TimeSpaceDetParityAndErasure
