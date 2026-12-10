/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnionFind17.MainResults.ErasureParity
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The leaf-elimination decoder

Algorithm 1 of [UnionFind17] uses erasure decoding after syndrome
validation. This module executes the leaf-elimination step on a
supplied forest order. Each step reads its leaf bit, records one
edge bit, and updates the syndrome at that edge's endpoints.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.UnionFind17.MainResults.ErasedEdges

variable {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- The list lists each remaining edge with its leaf at elimination time. -/
def PeelingOrder (g : ErasedEdges V E) : List (E × V) → Prop
  | [] => True
  | (e, v) :: rest =>
      ((g.left e = v ∧ g.right e ≠ v) ∨ (g.right e = v ∧ g.left e ≠ v)) ∧
      e ∉ rest.map Prod.fst ∧
      (∀ f ∈ rest.map Prod.fst, g.left f ≠ v ∧ g.right f ≠ v) ∧ g.PeelingOrder rest

/-- The boundary update for removing a known edge bit acts only at the two endpoints. -/
theorem boundary_peel_bit (g : ErasedEdges V E) (e : E) (b : ZMod 2) :
    g.boundary (Pi.single e b) = b • (vertexBit (g.left e) + vertexBit (g.right e)) := by
  have hsingle : Pi.single e b = b • Pi.single e (1 : ZMod 2) := by
    ext f
    by_cases h : f = e
    · subst f
      simp
    · simp [Pi.single_eq_of_ne h]
  rw [hsingle, map_smul, boundary_single]

/-- Read the leaf bit, remove that contribution from the syndrome,
and continue with the remaining edges. -/
def peelWord (g : ErasedEdges V E) : List (E × V) → (V → ZMod 2) → (E → ZMod 2)
  | [], _ => 0
  | (e, v) :: rest, syndrome =>
      let bit := Pi.single e (syndrome v)
      bit + g.peelWord rest
        (syndrome - syndrome v • (vertexBit (g.left e) + vertexBit (g.right e)))

private theorem leaf_reads_edge (g : ErasedEdges V E) (x : E → ZMod 2) (e : E) (v : V)
    (rest : List (E × V)) (h : g.PeelingOrder ((e, v) :: rest))
    (hx : ∀ f ∉ (((e, v) :: rest).map Prod.fst), x f = 0) :
    g.boundary x v = x e := by
  simp only [boundary, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single e]
  · rcases h.1 with h₁ | h₁
    · simp [vertexBit, h₁.1, h₁.2]
    · simp [vertexBit, h₁.1, h₁.2]
  · intro f _ hfe
    by_cases hf : f ∈ rest.map Prod.fst
    · obtain ⟨hl, hr⟩ := h.2.2.1 f hf
      simp [vertexBit, hl, hr]
    · rw [hx f (by simp [hfe, hf]), zero_mul]
  · simp

/-- Peeling recovers every chain supported on the given forest from its
syndrome alone. In particular the supported solution is unique. -/
theorem peel_word_recovers (g : ErasedEdges V E) (order : List (E × V))
    (horder : g.PeelingOrder order) (x : E → ZMod 2)
    (hx : ∀ e ∉ order.map Prod.fst, x e = 0) :
    g.peelWord order (g.boundary x) = x := by
  induction order generalizing x with
  | nil =>
    funext e
    exact (hx e (by simp)).symm
  | cons step rest ih =>
    rcases step with ⟨e, v⟩
    have hread := g.leaf_reads_edge x e v rest horder hx
    let residual : E → ZMod 2 := x - Pi.single e (x e)
    have hrest (f : E) (hf : f ∉ rest.map Prod.fst) : residual f = 0 := by
      dsimp only [residual, Pi.sub_apply]
      by_cases he : f = e
      · subst f
        simp
      · have hz := hx f (by simp [he, hf])
        simp [Pi.single_eq_of_ne he, hz]
    simp only [peelWord, hread, ← g.boundary_peel_bit, ← map_sub]
    rw [ih horder.2.2.2 _ hrest]
    dsimp only [residual]
    abel

/-- A consistent measured syndrome produces a supported correction on the
supplied forest, using the executable leaf-elimination rules. -/
theorem peel_word_spec (g : ErasedEdges V E) (order : List (E × V))
    (horder : g.PeelingOrder order) (observed : V → ZMod 2)
    (hconsistent : ∃ x : E → ZMod 2, (∀ e ∉ order.map Prod.fst, x e = 0) ∧ g.boundary x = observed) :
    (∀ e ∉ order.map Prod.fst, g.peelWord order observed e = 0) ∧
      g.boundary (g.peelWord order observed) = observed := by
  obtain ⟨x, hs, rfl⟩ := hconsistent
  rw [g.peel_word_recovers order horder x hs]
  exact ⟨hs, rfl⟩

end Qatlib.Papers.UnionFind17.MainResults.ErasedEdges
