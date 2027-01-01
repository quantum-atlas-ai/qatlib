/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.OrbitTag
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reading the invariant from a physical diagram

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

/-- Each concrete image contains a distinct pair whose tag is its
index. The indexing convention is a=0 through e=4. -/
theorem Shows.pair (h : Shows i F) :
    ∃ u v, u ≠ v ∧ F = {u,v} ∧ tag u v = i := by
  fin_cases i <;> obtain ⟨e,rfl⟩ := h
  all_goals
    first | unfold together | unfold Reciprocal.pair | unfold CommonHead.pair |
      unfold DisjointEnds.pair | unfold Chain.pair
    refine ⟨_,_,?_,rfl,?_⟩ <;> simp [tag,Simplex.flip,node]

/-- Once the physical pair is known, the diagram index is forced. -/
theorem Shows.index (h : Shows i {u,v}) (hn : u ≠ v) : tag u v = i := by
  obtain ⟨w,z,_,hf,hg⟩ := h.pair
  exact (reorder hn hf).trans hg

/-- Images of different diagrams cannot coincide. -/
theorem Shows.unique (h : Shows i F) (ht : Shows j F) : i = j := by
  obtain ⟨u,v,hn,rfl,he⟩ := h.pair
  exact he.symm.trans (ht.index hn)

/-- Equal marked sets under an arbitrary automorphism require the
same configuration. No preservation of the colors was assumed. -/
theorem Shows.necessary (hm : 3 ≤ m) (h : Shows i F) (ht : Shows j G)
    {σ : Equiv.Perm (Vertex m)} (hs : Preserves σ) (he : F.map σ.toEmbedding = G) : i = j := by
  obtain ⟨u,v,hn,rfl,hu⟩ := h.pair
  rw [Finset.map_insert,Finset.map_singleton] at he
  subst G
  exact hu.symm.trans ((hs.tag_eq hm u v).symm.trans (ht.index (σ.injective.ne hn)))

end Placement

end Qatlib.Papers.WongMultimark16.Search.Physical
