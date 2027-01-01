/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexSymmetry
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering cliques and the matching from the uncolored graph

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

/-- The graph structure is the only constraint on its automorphisms. -/
def Preserves (σ : Equiv.Perm (Vertex m)) :=
  ∀ u v, adjacency m (σ u) (σ v) = adjacency m u v

/-- A bridge is in no triangle. -/
theorem no_triangle (h : adjacency m u w ≠ 0) (ht : adjacency m (Simplex.flip u) w ≠ 0) :
    False := by
  rcases edge.mp h with h|rfl
  · rcases edge.mp ht with ht|ht
    · exact flip_ne u (ht.1.trans h.1.symm)
    · exact h.2 ht.symm
  exact ht (loopless _)

/-- When M ≥ 3 every internal edge has a third vertex in the same row. -/
theorem witness (hm : 3 ≤ m) (he : u.1 = v.1) (hn : u ≠ v) :
    ∃ w, adjacency m u w ≠ 0 ∧ adjacency m v w ≠ 0 := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  change a = c at he
  subst c
  have hb : b ≠ d := by intro h; exact hn (by rw [h])
  have hz : ({b,d} : Finset (Arm a)).card < (Finset.univ : Finset (Arm a)).card := by
    rw [Finset.card_pair hb,Finset.card_univ,arms]
    exact hm
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hz
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs
  refine ⟨⟨a,s⟩,edge.mpr (.inl ⟨rfl,?_⟩),edge.mpr (.inl ⟨rfl,?_⟩)⟩
  · exact fun h => hs.1 (Subtype.ext (same.mp h).2.symm)
  · exact fun h => hs.2 (Subtype.ext (same.mp h).2.symm)

/-- Being in the same clique can be tested on the raw graph. -/
theorem same_row (hm : 3 ≤ m) :
    u.1 = v.1 ↔ u = v ∨ (adjacency m u v ≠ 0 ∧
      ∃ w, adjacency m u w ≠ 0 ∧ adjacency m v w ≠ 0) := by
  constructor
  · intro h
    by_cases hn : u = v
    · exact .inl hn
    exact .inr ⟨edge.mpr (.inl ⟨h,hn⟩),witness hm h hn⟩
  rintro (rfl|⟨h,w,hw,hz⟩)
  · rfl
  rcases edge.mp h with h|rfl
  · exact h.1
  exact (no_triangle hw hz).elim

variable {σ : Equiv.Perm (Vertex m)}

/-- Every graph automorphism permutes the cliques. -/
theorem Preserves.row (hs : Preserves σ) (hm : 3 ≤ m) (u v : Vertex m) :
    (σ u).1 = (σ v).1 ↔ u.1 = v.1 := by
  rw [same_row hm,same_row hm,σ.apply_eq_iff_eq,hs]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact
    ⟨fun ⟨w,h₁,h₂⟩ => by
      obtain ⟨x,rfl⟩ := σ.surjective w
      rw [hs] at h₁ h₂
      exact ⟨x,h₁,h₂⟩,
    fun ⟨w,h₁,h₂⟩ => ⟨σ w,by rwa [hs],by rwa [hs]⟩⟩

/-- The matching is also intrinsic. -/
theorem Preserves.matching (hs : Preserves σ) (hm : 3 ≤ m) (u : Vertex m) :
    σ (Simplex.flip u) = Simplex.flip (σ u) := by
  have he : adjacency m (σ u) (σ (Simplex.flip u)) ≠ 0 := by
    rw [hs]
    exact edge.mpr (.inr rfl)
  exact (edge.mp he).resolve_left fun h => (flip_ne u).symm ((hs.row hm _ _).mp h.1)

end Placement

end Qatlib.Papers.WongMultimark16.Search.Physical
