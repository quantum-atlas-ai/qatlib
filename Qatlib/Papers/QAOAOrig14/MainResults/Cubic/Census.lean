/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Disjoint
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# Counting the three kinds of support

Evaluate a fixed weight on each type of support and add those values.
This gives the vertex budget and later the edge and cut identities.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open SimpleGraph
open scoped Classical

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {A : Type} [AddCommMonoid A] (s : Finset V)

/-- Evaluate a weight specified separately for triangles, crossed
squares and complete components. -/
def byShape (t d k : A) : A :=
  (if s.card = 3 then t else 0) +
  (if s.card = 4 ∧ ¬complete G s then d else 0) +
  (if s.card = 4 ∧ complete G s then k else 0)

variable {G s} {a b c d : V}

/-- A triangle picks the first weight. -/
theorem byShape_triangle (h : tri G a b c) (x y z : A) :
    byShape G {a,b,c} x y z = x := by simp [byShape,h.card]

/-- A pair of triangles picks the third weight exactly when
its two tips are themselves adjacent. -/
theorem byShape_pair (h : tri G a b c) (g : tri G a b d) (hne : c ≠ d) (x y z : A) :
    byShape G {a,b,c,d} x y z = if G.Adj c d then z else y := by
  by_cases he : G.Adj c d <;> simp [byShape,pair_card h g hne,complete_pair h g hne,he]

/-- Vertex count on a support before summing over disjoint pieces. -/
theorem piece.card (hs : piece G s) : s.card = byShape G s 3 4 4 := by
  rcases hs with ⟨a,b,c,h,rfl,_⟩|⟨a,b,c,d,h,g,hn,rfl⟩
  · rw [byShape_triangle h,h.card]
  · rw [byShape_pair h g hn,pair_card h g hn,ite_self]

variable [Fintype V]

/-- Sum identical per-type contributions over the full census. -/
theorem shape_sum (G : SimpleGraph V) (t d k : A) :
    ∑ s ∈ pieces G, byShape G s t d k = T G • t + S G • d + K G • k := by
  simp only [byShape, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const,T,S,K]

variable [G.LocallyFinite] (hd : G.IsRegularOfDegree 3)
include hd

/-- The domain inequality of Eq. (35), also reserving four sites
for each complete component in a disconnected graph. -/
theorem vertex_budget : 4*S G + 3*T G + 4*K G ≤ Fintype.card V := by
  have hl := Finset.card_le_univ ((pieces G).biUnion id)
  rw [Finset.card_biUnion (pieces_disjoint G hd)] at hl
  have he : ∑ s ∈ pieces G, s.card = ∑ s ∈ pieces G, byShape G s 3 4 4 :=
    Finset.sum_congr rfl fun _ h => ((mem_pieces G).mp h).card
  change ∑ s ∈ pieces G, s.card ≤ Fintype.card V at hl
  rw [he,shape_sum] at hl
  simp only [smul_eq_mul] at hl
  omega

variable [Fintype G.edgeSet]

omit [DecidableEq V] in
/-- Handshaking in the paper's normalization, before division by two. -/
theorem edge_number : 2 * G.edgeFinset.card = 3 * Fintype.card V := by
  classical
  have he : ∑ v, G.degree v = 2 * G.edgeFinset.card := by
    convert! G.sum_degrees_eq_twice_card_edges using 1
    · congr 2
      funext v
      congr 1
      exact Subsingleton.elim _ _
    · congr 3
      exact Subsingleton.elim _ _
  rw [← he]
  simp only [hd.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
