/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.CommonCount

@[expose] public section

/-!
# The triangle configurations of Section V

Supports are unordered finite vertex sets. This counts each shape
once even when its vertices admit several orders. A pair of triangles
with a common edge includes the complete four-vertex exception.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open SimpleGraph

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- Three pairwise adjacent vertices. -/
def tri (a b c : V) : Prop := G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

/-- All common neighbors of the endpoints of any internal edge
belong to the same support. -/
def sealed (s : Finset V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c, tri G a b c → c ∈ s

/-- Distinct vertices of this support cannot share an outside neighbor. -/
def separateExits (s : Finset V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ c, c ∉ s → G.Adj a c → ¬ G.Adj b c

/-- A support with all internal edges present. -/
def complete (s : Finset V) : Prop := ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b

/-- Either a single isolated triangle or two triangles with a
common edge. The latter includes a complete component on four sites. -/
def piece (s : Finset V) : Prop :=
  (∃ a b c, tri G a b c ∧ s = {a,b,c} ∧ sealed G s) ∨
  (∃ a b c d, tri G a b c ∧ tri G a b d ∧ c ≠ d ∧ s = {a,b,c,d})

variable {G} {a b c d : V}

/-- A triangle has three distinct vertices. -/
theorem tri.card (h : tri G a b c) : ({a,b,c} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨_,_,_,h.1.ne,h.2.1.ne,h.2.2.ne,rfl⟩

/-- All three sides of the triangle are present, regardless of order. -/
theorem tri.complete (h : tri G a b c) : complete G {a,b,c} := by
  intro x hx y hy hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | exact (hne rfl).elim | exact h.1 | exact h.2.1 | exact h.2.2 |
      exact h.1.symm | exact h.2.1.symm | exact h.2.2.symm

/-- The closed-triangle formulation is precisely the paper's
requirement that the three departing edges have different destinations. -/
theorem tri.sealed_iff (h : tri G a b c) :
    sealed G {a,b,c} ↔ separateExits G {a,b,c} := by
  constructor
  · intro ht x hx y hy hn z hz hxz hyz
    exact hz (ht x hx y hy z ⟨h.complete x hx y hy hn,hxz,hyz⟩)
  · intro ht x hx y hy z hxy
    by_contra hz
    exact ht x hx y hy hxy.1.ne z hz hxy.2.1 hxy.2.2

/-- A pair of triangles with two different tips uses four vertices. -/
theorem pair_card (h : tri G a b c) (g : tri G a b d) (hne : c ≠ d) :
    ({a,b,c,d} : Finset V).card = 4 := by
  simp [h.1.ne,h.2.1.ne,h.2.2.ne,g.2.1.ne,g.2.2.ne,hne]

/-- The two tips are adjacent exactly in the complete four-site case. -/
theorem complete_pair (h : tri G a b c) (g : tri G a b d) (hne : c ≠ d) :
    complete G {a,b,c,d} ↔ G.Adj c d := by
  constructor
  · exact fun hc => hc c (by simp) d (by simp) hne
  · intro hcd x hx y hy hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
      first | exact (hn rfl).elim | exact h.1 | exact h.2.1 | exact h.2.2 |
        exact h.1.symm | exact h.2.1.symm | exact h.2.2.symm |
        exact g.2.1 | exact g.2.2 | exact g.2.1.symm | exact g.2.2.symm |
        exact hcd | exact hcd.symm

variable [G.LocallyFinite]

/-- A list of three different neighbors exhausts the neighborhood. -/
theorem saturated (hd : G.IsRegularOfDegree 3) (hb : G.Adj a b)
    (hc : G.Adj a c) (he : G.Adj a d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    G.neighborFinset a = {b,c,d} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff,hb,hc,he]
  · rw [card_neighborFinset_eq_degree,hd]
    exact (Finset.card_eq_three.mpr ⟨b,c,d,hbc,hbd,hcd,rfl⟩).ge

/-- A depth-one edge reaches exactly six vertices minus the number
of common neighbors, giving the sizes of the three types in Eq. (18). -/
theorem edge_width (hd : G.IsRegularOfDegree 3) (a b : V) :
    (G.neighborFinset a ∪ G.neighborFinset b).card + commonCount G s(a,b) = 6 := by
  rw [commonCount_mk, Finset.card_union_add_card_inter, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree, hd, hd]

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
