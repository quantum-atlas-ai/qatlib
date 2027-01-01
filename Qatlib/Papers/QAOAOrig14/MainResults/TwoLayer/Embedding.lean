/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Arm

@[expose] public section

/-!
# Injective tree coordinates away from short cycles

Within one arm, a collision gives a triangle or square. Across the two
arms the furthest collision gives a pentagon through the central edge.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

variable {u v : V} [G.LocallyFinite] (hd : G.IsRegularOfDegree 3) (h : G.Adj u v)

private theorem child_leaf (hu : Safe G u) (i j k : Bool) :
    child hd h i ≠ leaf hd h j k := by
  intro he
  exact hu.tri (child_info hd h j).2 (leaf_info hd h j k).2
    (he ▸ (child_info hd h i).2.symm)

private theorem same_leaf (hu : Safe G u) {i j k l : Bool}
    (he : leaf hd h i j = leaf hd h k l) : i = k ∧ j = l := by
  have h₁ : i = k := by
    by_contra hn
    exact hu.square (child_info hd h i).2 (leaf_info hd h i j).2
      (he.symm ▸ (leaf_info hd h k l).2.symm) (child_info hd h k).2.symm
      (leaf_info hd h i j).1.symm (fun eq => hn (child_injective hd h eq))
  subst k
  exact ⟨rfl,child_injective hd (child_info hd h i).2.symm he⟩

/-- On a safe side all seven coordinates differ. -/
theorem side_injective (hu : Safe G u) : Function.Injective (side hd h) := by
  rintro (_|⟨i,_|j⟩) (_|⟨k,_|l⟩) he
  · rfl
  · exact False.elim ((child_info hd h k).2.ne he)
  · exact False.elim ((leaf_info hd h k l).1.symm he)
  · exact False.elim ((child_info hd h i).2.ne.symm he)
  · rw [child_injective hd h he]
  · exact False.elim (child_leaf hd h hu i k l he)
  · exact False.elim ((leaf_info hd h i j).1 he)
  · exact False.elim ((child_leaf hd h hu k i j).symm he)
  · obtain ⟨rfl,rfl⟩ := same_leaf hd h hu (i := i) (j := j) (k := k) (l := l) he
    rfl

private theorem leaf_far (hu : Safe G u) (i j : Bool) : leaf hd h i j ≠ v := by
  intro he
  exact hu.tri (child_info hd h i).2 (leaf_info hd h i j).2 (he.symm ▸ h.symm)

private theorem across_children (hu : Safe G u) (i j : Bool) :
    child hd h i ≠ child hd h.symm j := by
  intro he
  exact hu.tri h (child_info hd h.symm j).2 (he ▸ (child_info hd h i).2.symm)

private theorem across_middle (hu : Safe G u) (i j k : Bool) :
    leaf hd h i j ≠ child hd h.symm k := by
  intro he
  exact hu.square (child_info hd h i).2 (leaf_info hd h i j).2
    (he.symm ▸ (child_info hd h.symm k).2.symm) h.symm
    (leaf_info hd h i j).1.symm (child_info hd h i).1

private theorem across_ends (hu : Safe G u) (i j k l : Bool) :
    leaf hd h i j ≠ leaf hd h.symm k l := by
  intro he
  exact hu.pentagon (child_info hd h i).2 (leaf_info hd h i j).2
    (he.symm ▸ (leaf_info hd h.symm k l).2.symm) (child_info hd h.symm k).2.symm h.symm
    (leaf_info hd h i j).1.symm (across_children hd h hu i k) (leaf_far hd h hu i j)
    (child_info hd h.symm k).1 (child_info hd h i).1.symm

/-- No site occurs on both arms at a nonexceptional edge. -/
theorem sides_disjoint (hu : Safe G u) (hv : Safe G v) :
    ∀ s t, side hd h s ≠ side hd h.symm t := by
  rintro (_|⟨i,_|j⟩) (_|⟨k,_|l⟩)
  · exact h.ne
  · exact (child_info hd h.symm k).1.symm
  · exact (leaf_far hd h.symm hv k l).symm
  · exact (child_info hd h i).1
  · exact across_children hd h hu i k
  · exact (across_middle hd h.symm hv k l i).symm
  · exact leaf_far hd h hu i j
  · exact across_middle hd h hu i j k
  · exact across_ends hd h hu i j k l

/-- The fourteen-vertex model embeds faithfully at every safe edge. -/
theorem node_injective (hu : Safe G u) (hv : Safe G v) : Function.Injective (node hd h) := by
  rintro ⟨_|_,s⟩ ⟨_|_,t⟩ he
  · rw [side_injective hd h hu he]
  · exact False.elim (sides_disjoint hd h hu hv s t he)
  · exact False.elim (sides_disjoint hd h hu hv t s he.symm)
  · rw [side_injective hd h.symm hv he]

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
