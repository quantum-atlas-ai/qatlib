/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Triangles
public import Qatlib.Papers.WongMultimark16.Search.Physical.PairA
public import Qatlib.Papers.WongMultimark16.Search.Physical.PairB
public import Qatlib.Papers.WongMultimark16.Search.Physical.PairC
public import Qatlib.Papers.WongMultimark16.Search.Physical.PairD
public import Qatlib.Papers.WongMultimark16.Search.Physical.PairE
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The invariant that distinguishes the five two-mark configurations

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n : ℕ} {u v w z : Vertex m} {F G : Finset (Vertex m)} {i j : Fin 5}

namespace Placement

/-- The order 0 through 4 follows Figures 4a through 4e. -/
def tag (u v : Vertex m) : Fin 5 :=
  if u.1 = v.1 then 0
  else if v = Simplex.flip u then 1
  else if (Simplex.flip u).1 = (Simplex.flip v).1 then 2
  else if (Simplex.flip u).1 = v.1 ∨ (Simplex.flip v).1 = u.1 then 4
  else 3

/-- Interchanging the two marks does not affect the tag. -/
theorem swap (u v : Vertex m) : tag u v = tag v u := by
  unfold tag
  refine if_congr eq_comm rfl (if_congr flip_iff rfl ?_)
  exact if_congr eq_comm rfl (if_congr or_comm rfl rfl)

/-- An arbitrary automorphism preserves the tag. -/
theorem Preserves.tag_eq {σ : Equiv.Perm (Vertex m)} (hs : Preserves σ) (hm : 3 ≤ m)
    (u v : Vertex m) : tag (σ u) (σ v) = tag u v := by
  simp only [tag,← hs.matching hm,hs.row hm,σ.apply_eq_iff_eq]

/-- Reading the tag off an arbitrary enumeration of a two-element set. -/
theorem reorder (hn : u ≠ v) (hf : ({u,v} : Finset (Vertex m)) = {w,z}) :
    tag u v = tag w z := by
  have hu : u ∈ ({w,z} : Finset (Vertex m)) := by rw [← hf]; simp
  have hv : v ∈ ({w,z} : Finset (Vertex m)) := by rw [← hf]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · contradiction
  · rfl
  · exact swap _ _
  · contradiction

/-- The two marked vertices with a shared starting clique. -/
def together (e : Fin 3 ↪ Label m) : Finset (Vertex m) :=
  {node (e.injective.ne (show (1 : Fin 3) ≠ 0 by decide)),
   node (e.injective.ne (show (2 : Fin 3) ≠ 0 by decide))}

/-- This specialization agrees with the general same-clique chart. -/
theorem together_marks (e : Fin 3 ↪ Label m) :
    together e = SameClique.marks (e 0) {e 1,e 2} := by
  ext1 v
  simp only [together,SameClique.marks,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton,same,node,and_or_left]

/-- The exact physical configuration, with arbitrary injective choices
of the participating clique labels. -/
def Shows (i : Fin 5) (F : Finset (Vertex m)) : Prop :=
  match i with
  | 0 => ∃ e, F = together e
  | 1 => ∃ e, F = Reciprocal.pair e
  | 2 => ∃ e, F = CommonHead.pair e
  | 3 => ∃ e, F = DisjointEnds.pair e
  | 4 => ∃ e, F = Chain.pair e

end Placement

end Qatlib.Papers.WongMultimark16.Search.Physical
