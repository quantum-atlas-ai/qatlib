/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ProbStructure26.StatePrep.DickeIsolation
import Qatlib.Papers.ProbStructure26.StatePrep.RecursiveAmplitudes

/-! Consumer checks for an ordered split with zero labels, a nonuniform
two-level preparation, and packed transfers between two child registers. -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ProbStructure26.StatePrep
open Qatlib.Papers.ProbStructure26.StatePrep (packed)

/-- A nonuniform law with both an interior zero and a trailing zero. -/
private noncomputable def mass : Fin 4 → ℝ := ![1 / 4, 0, 3 / 4, 0]

/-- Nonnegativity of the concrete four-label law. -/
private theorem mass_nonneg (i : Fin 4) : 0 ≤ mass i := by
  fin_cases i <;> norm_num [mass]

/-- The concrete four-label law has total mass one. -/
private theorem mass_total : ∑ i, mass i = 1 := by
  norm_num [Fin.sum_univ_four, mass]

example : splitRotation (1 / 4) (3 / 4) (Real.sqrt (1 / 4 + 3 / 4)) =
    (Real.sqrt (1 / 4), Real.sqrt (3 / 4)) :=
  split_rotation_sqrt (by norm_num) (by norm_num)

example : orderedSplit 3 mass 1 (2 : Fin 4) = Real.sqrt (3 / 4) ∧
    orderedSplit 3 mass 1 (3 : Fin 4) = 0 := by
  have carry : Real.sqrt (∑ i : Fin 4, mass i) = 1 :=
    (congrArg Real.sqrt mass_total).trans Real.sqrt_one
  have coords (i : Fin 4) : orderedSplit 3 mass 1 i = Real.sqrt (mass i) :=
    (congrArg (fun a => orderedSplit 3 mass a i) carry.symm).trans
      (ordered_split_eq_sqrt 3 mass mass_nonneg i)
  constructor
  · simpa [mass] using coords 2
  · simpa [mass] using coords 3

/-- A nontrivial conditional block used on both sides of the root split. -/
private noncomputable def child : SplitTree :=
  .split 3 mass mass_nonneg mass_total (fun _ => .leaf) (fun _ => .leaf)

/-- Every root branch has two independently prepared, nontrivial children. -/
private noncomputable def tree : SplitTree :=
  .split 3 mass mass_nonneg mass_total (fun _ => child) (fun _ => child)

/-- A branch with positive, distinct left and right conditional probabilities. -/
private def outcome : tree.Outcome := ⟨2, (⟨0, ((), ())⟩, ⟨2, ((), ())⟩)⟩

example : tree.state outcome = Real.sqrt (9 / 64) ∧ ‖tree.state‖ = 1 := by
  obtain ⟨coords, unitNorm⟩ := tree.state_preparation
  refine ⟨?_, unitNorm⟩
  rw [coords]
  change Real.sqrt (mass 2 * ((mass 0 * (1 * 1)) * (mass 2 * (1 * 1)))) = _
  norm_num [mass]

example : PackedBoundaryMatch (1 : Fin 4) (packed 4 2) :=
  (packed_boundary_match_iff (w := 2) (1 : Fin 4) (by decide)).2 (Or.inl rfl)

example : (packedBoundaryControls (1 : Fin 4)).card ≤ 2 :=
  packed_boundary_controls_card 1

example :
    (packedBoundaryControls (1 : Fin 4)).card +
      (packedBoundaryControls (2 : Fin 4)).card ≤ 4 ∧
    (PackedBoundaryMatch (1 : Fin 4) (packed 4 2) ∧
      PackedBoundaryMatch (2 : Fin 4) (packed 4 2) ∧
      packed 4 2 (1 : Fin 4) ≠ packed 4 2 (2 : Fin 4)) ∧
    ¬ (PackedBoundaryMatch (1 : Fin 4) (packed 4 1) ∧
      PackedBoundaryMatch (2 : Fin 4) (packed 4 2) ∧
      packed 4 1 (1 : Fin 4) ≠ packed 4 2 (2 : Fin 4)) := by
  obtain ⟨count, isolates⟩ := packed_transfer_isolation (1 : Fin 4) (2 : Fin 4)
  refine ⟨count, (isolates 2 2 (by decide) (by decide)).2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
  intro h
  have invalid := (isolates 1 2 (by decide) (by decide)).1 h
  norm_num at invalid

#print axioms split_rotation_sqrt
#print axioms ordered_split_eq_sqrt
#print axioms SplitTree.state_preparation
#print axioms packed_boundary_match_iff
#print axioms packed_boundary_controls_card
#print axioms packed_transfer_isolation
