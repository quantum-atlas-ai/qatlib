/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Embedding

@[expose] public section

/-!
# The exact edge set in Figure (36)

The clipped cost includes the central edge, the four edges going out
from its endpoints, and eight terminal edges. Edges solely between
terminal vertices are absent from the depth-two causal calculation.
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

/-- The two immediate and four terminal edges on one side. -/
def arm (f : Side → V) :=
  Finset.univ.biUnion fun i : Bool =>
    insert s(f none,f (some (i,none)))
      (Finset.univ.image fun j : Bool => s(f (some (i,none)),f (some (i,some j))))

/-- Distinguished central edge of the two-sided model. -/
def center (f : Node → V) := s(f (false,none),f (true,none))

/-- The complete marked model (36), allowing relabeling by f. -/
def tree (f : Node → V) :=
  insert (center f) (arm (fun s => f (false,s)) ∪ arm (fun s => f (true,s)))

/-- Relabeling the register also relabels every edge of the tree. -/
theorem tree_map {W : Type} [DecidableEq W] (f : Node → V) (g : V → W) :
    (tree f).image (Sym2.map g) = tree (g ∘ f) := by
  simp only [tree,arm,center,Finset.image_insert,Finset.image_union,Finset.biUnion_image,
    Finset.image_image,Function.comp_def,Sym2.map_mk]

/-- The marked model has exactly thirteen edges. -/
theorem tree_card : (tree (id : Node → Node)).card = 13 := by decide

variable {u v : V} [G.LocallyFinite] (hd : G.IsRegularOfDegree 3) (h : G.Adj u v)

private theorem next_sites :
    Finset.univ.image (child hd h) = children G v u := by
  ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and,child_range]

/-- Each outward arm is exactly the clipped cost on that side. -/
theorem arm_downward : arm (side hd h) = downward G 2 v u := by
  rw [downward,← next_sites hd h,Finset.image_biUnion]
  unfold arm
  refine congrArg (Finset.univ.biUnion (α := Bool)) ?_
  funext i
  rw [downward,← next_sites hd (child_info hd h i).2.symm,Finset.image_biUnion]
  simp only [downward]
  rfl

/-- The depth-two cone is the image of (36) at every cubic edge.
Away from the exceptions this map is injective. -/
theorem tree_cone : tree (node hd h) = treeEdges G 2 u v := by
  change insert s(u,v) (arm (side hd h) ∪ arm (side hd h.symm)) = _
  rw [arm_downward,arm_downward]
  rfl

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
