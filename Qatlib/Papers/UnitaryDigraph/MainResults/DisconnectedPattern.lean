/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnitaryDigraph.MainResults.Defs
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Disconnected strongly quadrangular patterns

For [Severini2003], Remark 6, take either matrix from Severini and Szöllősi,
[Corollary 3.7, (12)](https://arxiv.org/pdf/0709.3651v2), as the biadjacency matrix of a
loopless graph and adjoin a disjoint edge. Both the row and the column conditions of
Definition 2 hold. The two copies of the sixth index form the disjoint edge.
-/

set_option autoImplicit false
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs.Digraph

namespace Qatlib.Papers.UnitaryDigraph.MainResults.DisconnectedPattern

/-- Rows encode columns from the least significant bit upwards. The leading five by five
block is (12), with the extra entry in row three selected by the Boolean parameter. -/
def block (extra : Bool) (i j : Fin 6) : Bool :=
  (![0b011101, 0b011110, if extra then 0b011111 else 0b001111,
      0b010011, 0b010011, 0b100000] : Fin 6 → ℕ) i |>.testBit j.val

/-- The two bipartition classes of the twelve-vertex graph. -/
abbrev Vertex := Fin 6 ⊕ Fin 6

/-- The symmetric adjacency pattern formed from a block and its transpose. -/
def graph (extra : Bool) : Digraph Vertex where
  Adj
    | .inl i, .inr j => block extra i j = true
    | .inr j, .inl i => block extra i j = true
    | _, _ => False

instance (extra : Bool) : DecidableRel (graph extra).Adj := fun x y => by
  cases x <;> cases y <;> unfold graph <;> infer_instance

/-- The graph is undirected. -/
theorem symmetric (extra : Bool) (x y : Vertex) :
    (graph extra).Adj x y ↔ (graph extra).Adj y x := by cases x <;> cases y <;> rfl

/-- The bipartition excludes loops. -/
theorem loopless (extra : Bool) (v : Vertex) : ¬ (graph extra).Adj v v := by
  cases v <;> exact id

/-- Every vertex has an incoming and an outgoing edge, as required in Section 2. -/
theorem incident (extra : Bool) (v : Vertex) :
    ∃ w, (graph extra).Adj v w ∧ (graph extra).Adj w v := by
  have fw : ∀ i : Fin 6, ∃ j : Fin 6, block extra i j = true := by cases extra <;> decide
  have bw : ∀ j : Fin 6, ∃ i : Fin 6, block extra i j = true := by cases extra <;> decide
  cases v with
  | inl i => obtain ⟨j,hj⟩ := fw i; exact ⟨.inr j,hj,hj⟩
  | inr j => obtain ⟨i,hi⟩ := bw j; exact ⟨.inl i,hi,hi⟩

/-- The computed neighbor set uses the concrete Boolean adjacency table. -/
private def neighbors (extra : Bool) (x : Vertex) : Finset Vertex :=
  Finset.univ.filter fun y => (graph extra).Adj x y

/-- The first vertex has degree four, while a vertex on the disjoint edge has degree one.
In particular the preceding paragraph's discussion of strongly regular graphs is separate. -/
theorem unequal_degrees (extra : Bool) :
    ((graph extra).outNbrs (.inl 0)).ncard = 4 ∧ ((graph extra).outNbrs (.inl 5)).ncard = 1 := by
  have card (x : Vertex) : ((graph extra).outNbrs x).ncard = (neighbors extra x).card := by
    classical
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext y
    simp [neighbors]
  rw [card,card]
  cases extra <;> decide

/-- Membership in the last edge. -/
private def lastEdge : Vertex → Prop := Sum.elim (· = 5) (· = 5)

/-- Adjacency cannot leave the component consisting of the last edge. -/
private theorem edge_closed (extra : Bool) {v w : Vertex} (h : (graph extra).Adj v w) :
    lastEdge v → lastEdge w := by
  have hl : ∀ j : Fin 6, block extra 5 j = true → j = 5 := by cases extra <;> decide
  have hr : ∀ i : Fin 6, block extra i 5 = true → i = 5 := by cases extra <;> decide
  cases v with
  | inl i => cases w with
    | inl j => exact h.elim
    | inr j => intro e; change i = 5 at e; subst i; exact hl j h
  | inr j => cases w with
    | inr i => exact h.elim
    | inl i => intro e; change j = 5 at e; subst j; exact hr i h

/-- The last edge cannot reach a vertex of the ten-vertex bipartite pattern. -/
theorem disconnected (extra : Bool) : ¬ StronglyConnected (graph extra) := by
  intro h
  have closed {x y : Vertex} (path : Reachable (graph extra) x y) :
      lastEdge x → lastEdge y := by
    induction path with
    | refl => exact id
    | tail _ e ih => exact fun hx => edge_closed extra e (ih hx)
  exact (by decide : (0 : Fin 6) ≠ 5) (closed (h (.inl 5) (.inl 0)) rfl)

/-- The first two rows share column three and differ on column one. -/
theorem not_specular (extra : Bool) : ¬ Specular (graph extra) := by
  intro h
  have shared : ((graph extra).outNbrs (.inl 0) ∩ (graph extra).outNbrs (.inl 1)).Nonempty :=
    ⟨.inr 2, mem_outNbrs.mpr (by cases extra <;> decide), mem_outNbrs.mpr (by cases extra <;> decide)⟩
  have eq := h.1 (.inl 0) (.inl 1) (by decide) shared
  have h0 : (Sum.inr 0 : Vertex) ∈ (graph extra).outNbrs (.inl 0) :=
    mem_outNbrs.mpr (by cases extra <;> decide)
  rw [eq] at h0
  exact (by cases extra <;> decide : ¬ (graph extra).Adj (.inl 1) (.inr 0)) (mem_outNbrs.mp h0)

/-- The order on the two classes selects the block or its transpose. -/
def oriented (extra right : Bool) (i j : Fin 6) : Bool :=
  if right then block extra j i else block extra i j

/-- The columns containing at least two ones in the selected rows. -/
private def sharedCols (R : Fin 6 → Fin 6 → Bool) (s : Finset (Fin 6)) : Finset (Fin 6) :=
  Finset.univ.filter fun c => ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ R i c = true ∧ R j c = true

/-- Every row family satisfying the sharing premise has at least its size in shared columns.
The finite check covers both matrices and both transposes. -/
private theorem finite_rows (extra right : Bool) (s : Finset (Fin 6))
    (h : ∀ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ c, oriented extra right i c = true ∧ oriented extra right j c = true) :
    s.card ≤ (sharedCols (oriented extra right) s).card := by
  revert h s right extra
  decide +kernel

/-- Inclusion of one half into the vertex set. -/
private def side : Bool → Fin 6 → Vertex
  | false => .inl
  | true => .inr

/-- The rows of a vertex family that lie on the chosen side. -/
private def slice (s : Finset Vertex) (b : Bool) : Finset (Fin 6) :=
  if b then s.toRight else s.toLeft

/-- Membership of a coordinate in a slice is membership of its included vertex. -/
private theorem mem_slice (s : Finset Vertex) (b : Bool) (i : Fin 6) :
    i ∈ slice s b ↔ side b i ∈ s := by cases b <;> simp [slice, side]

/-- Each side labels distinct vertices. -/
private theorem side_injective (b : Bool) : Function.Injective (side b) := by
  cases b
  · exact Sum.inl_injective
  · exact Sum.inr_injective

/-- Across a pair of opposite sides the Boolean block gives precisely the adjacency relation. -/
private theorem across (e b : Bool) (i j : Fin 6) :
    (graph e).Adj (side b i) (side (!b) j) ↔ oriented e b i j = true := by cases b <;> rfl

/-- Every neighbor of a vertex on one side lies on the other side. -/
private theorem other_side {e b : Bool} {i : Fin 6} {x : Vertex}
    (h : (graph e).Adj (side b i) x) : ∃ j, x = side (!b) j := by
  cases b <;> cases x with
  | inl j => first | exact h.elim | exact ⟨j,rfl⟩
  | inr j => first | exact h.elim | exact ⟨j,rfl⟩

/-- Count a family of selected rows against a set containing all their shared columns. -/
private theorem family_bound (e : Bool) (s t : Finset Vertex)
    (sharing : ∀ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ∃ c, (graph e).Adj x c ∧ (graph e).Adj y c)
    (contained : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ c, (graph e).Adj x c → (graph e).Adj y c → c ∈ t) :
    s.card ≤ t.card := by
  have count (b : Bool) : (slice s b).card ≤ (slice t (!b)).card := by
    refine (finite_rows e b _ ?_).trans (Finset.card_le_card ?_)
    · intro i hi
      obtain ⟨y,hy,hne,c,hiC,hyC⟩ := sharing _ ((mem_slice s b i).mp hi)
      obtain ⟨k,rfl⟩ := other_side hiC
      have hrev := (symmetric e _ _).mp hyC
      obtain ⟨j,hj⟩ := other_side hrev
      simp only [Bool.not_not] at hj
      subst y
      exact ⟨j,(mem_slice _ _ _).mpr hy,fun h => hne (congrArg (side b) h),k,
        (across e b i k).mp hiC, (across e b j k).mp hyC⟩
    · intro k hk
      obtain ⟨i,hi,j,hj,hne,hiC,hjC⟩ := (Finset.mem_filter.mp hk).2
      apply (mem_slice _ _ _).mpr
      exact contained _ ((mem_slice _ _ _).mp hi) _ ((mem_slice _ _ _).mp hj)
        (fun h => hne (side_injective b h)) _ ((across e b i k).mpr hiC) ((across e b j k).mpr hjC)
  have l : s.toLeft.card ≤ t.toRight.card := count false
  have r : s.toRight.card ≤ t.toLeft.card := count true
  have hs := Finset.card_toLeft_add_card_toRight (u := s)
  have ht := Finset.card_toLeft_add_card_toRight (u := t)
  omega

/-- The outgoing neighborhood condition in Definition 2 holds for every selected family. -/
theorem outgoing_sq (e : Bool) : OutStronglyQuadrangular (graph e) := by
  classical
  rintro ⟨S,T,lt,sharing,contained⟩
  have bound := family_bound e S.toFinset T.toFinset (by
    intro x hx
    obtain ⟨c,hxC,hC⟩ := sharing x (Set.mem_toFinset.mp hx)
    simp only [outNbrsOthers, Set.mem_iUnion, exists_prop, mem_outNbrs] at hC
    obtain ⟨y,hy,hne,hyC⟩ := hC
    exact ⟨y,Set.mem_toFinset.mpr hy,Ne.symm hne,c,mem_outNbrs.mp hxC,hyC⟩) (by
    intro x hx y hy hne c hxC hyC
    exact Set.mem_toFinset.mpr (contained x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy)
      hne ⟨mem_outNbrs.mpr hxC,mem_outNbrs.mpr hyC⟩))
  rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card'] at lt
  exact (Nat.not_lt_of_ge bound) lt

/-- Symmetry identifies incoming and outgoing neighborhoods, giving the separate incoming condition. -/
theorem incoming_sq (e : Bool) : InStronglyQuadrangular (graph e) := by
  have eq (i : Vertex) : (graph e).inNbrs i = (graph e).outNbrs i := by
    ext j
    simpa only [mem_inNbrs,mem_outNbrs] using symmetric e j i
  simpa only [OutStronglyQuadrangular, InStronglyQuadrangular, inNbrsOthers, outNbrsOthers, eq]
    using outgoing_sq e

/-- Both one-sided conditions hold, hence so does the library's common-witness formulation. -/
theorem strongly_quadrangular (e : Bool) : StronglyQuadrangular (graph e) := by
  rintro ⟨S,T,_,hlt,_,hs,hc,_⟩
  exact outgoing_sq e ⟨S,T,hlt,hs,hc⟩

end Qatlib.Papers.UnitaryDigraph.MainResults.DisconnectedPattern
