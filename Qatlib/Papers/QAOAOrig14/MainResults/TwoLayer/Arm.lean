/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Short

@[expose] public section

/-!
# Labelling the two outward branches of a cubic edge

Each site of degree three has exactly two neighbours after its parent
is removed. This supplies explicit local coordinates even when a short
cycle makes two coordinates coincide.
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


/-- Seven prospective sites on one side of the central edge. -/
abbrev Side := Option (Bool × Option Bool)

/-- The fourteen positions in the maximal depth-two tree. -/
abbrev Node := Bool × Side

/-- Vertex count of the two-sided register in (36). -/
theorem node_card : Fintype.card Node = 14 := by
  simp [Node,Side]

variable {u v : V} [G.LocallyFinite] (hd : G.IsRegularOfDegree 3) (h : G.Adj u v)

/-- A bijective enumeration of the children of u away from v. -/
def pair := Fintype.equivOfCardEq (α := Bool) (β := ↥(children G v u))
  (by simp [children_card (D := 2) hd h.symm])

/-- The first hop on this side of the central edge. -/
def child (i : Bool) : V := (pair hd h i).val

/-- Each child is adjacent to the root and is distinct from the other root. -/
theorem child_info (i : Bool) :
    child hd h i ≠ v ∧ G.Adj u (child hd h i) :=
  mem_children.mp (pair hd h i).property

/-- The two children are distinct. -/
theorem child_injective : Function.Injective (child hd h) :=
  fun _ _ he => (pair hd h).injective (Subtype.ext he)

/-- Every allowable first hop is present. -/
theorem child_range (x : V) : (∃ i, child hd h i = x) ↔ x ∈ children G v u := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (pair hd h i).property
  · intro hx
    exact ⟨(pair hd h).symm ⟨x,hx⟩,by simp [child]⟩

/-- A second outward move, excluding the immediate return. -/
def leaf (i j : Bool) := child hd (child_info hd h i).2.symm j

/-- Every terminal site is adjacent to its parent and distinct from the root. -/
theorem leaf_info (i j : Bool) :
    leaf hd h i j ≠ u ∧ G.Adj (child hd h i) (leaf hd h i j) :=
  child_info hd (child_info hd h i).2.symm j

/-- The map from one seven-site half of the tree to the ambient register. -/
def side : Side → V
  | none => u
  | some (i,none) => child hd h i
  | some (i,some j) => leaf hd h i j

/-- Root, child and leaf coordinates on either side of the central edge. -/
def node : Node → V
  | (false,t) => side hd h t
  | (true,t) => side hd h.symm t

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
