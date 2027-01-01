/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Incidence geometry of the measured hyperedge

A length-r Berge cycle is a simple cycle of length 2r in the
incidence graph. We separate the newly reached edges and sites
at each round. In particular the retained edges do not include
arbitrary further edges whose endpoints all lie in the last layer.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Sum

variable {V E : Type} (H : E → Finset V)

/-- An incidence is an undirected link from a site to an edge label. -/
def incidence : SimpleGraph (V ⊕ E) where
  Adj
    | inl v, inr e => v ∈ H e
    | inr e, inl v => v ∈ H e
    | _,_ => False
  symm := ⟨by intro x y;cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x;cases x <;> exact id⟩

/-- Berge girth greater than 2p+1 in Theorem 2, with acyclic
hypergraphs admitted. The incidence count is twice the Berge length. -/
def largeGirth (p : ℕ) : Prop :=
  ∀ (x : V ⊕ E) (w : (incidence H).Walk x x), w.IsCycle → 4*p+2 < w.length

/-- Each hyperedge has exactly k+1 distinct sites. -/
def uniform (k : ℕ) : Prop := ∀ e, (H e).card = k+1

variable [DecidableEq V] [Fintype E]

/-- The edge labels incident on a site. -/
def starAt (v : V) : Finset E := Finset.univ.filter fun e => v ∈ H e

/-- Degree D+1 as in Eq. (8.3). -/
def regular (D : ℕ) : Prop := ∀ v, (starAt H v).card = D+1

/-- Membership in the incident-edge set. -/
theorem mem_starAt {e : E} {v : V} : e ∈ starAt H v ↔ v ∈ H e := by
  simp [starAt]

variable [DecidableEq E] (r : E)

/-- Retained edges after t outward expansions from the measured edge r. -/
def edges : ℕ → Finset E
  | 0 => {r}
  | t+1 => ((edges t).biUnion H).biUnion (starAt H)

/-- All sites incident to the retained edges. -/
def vertices (t : ℕ) := (edges H r t).biUnion H

/-- Sites from earlier rounds, empty at the root. -/
def earlier : ℕ → Finset V
  | 0 => ∅
  | t+1 => vertices H r t

/-- Newly exposed sites. -/
def front (t : ℕ) := vertices H r t \ earlier H r t

/-- The next edge layer. -/
def branches (t : ℕ) := edges H r (t+1) \ edges H r t

/-- A site belongs to the ball exactly when a retained edge contains it. -/
theorem mem_vertices {t : ℕ} {v : V} :
    v ∈ vertices H r t ↔ ∃ e ∈ edges H r t, v ∈ H e :=
  Finset.mem_biUnion

/-- An edge is retained by the next expansion if it meets the ball. -/
theorem mem_next {t : ℕ} {e : E} :
    e ∈ edges H r (t+1) ↔ ∃ v ∈ vertices H r t, v ∈ H e := by
  simp only [edges,vertices,Finset.mem_biUnion,mem_starAt]

/-- The radius-zero ball contains exactly the measured sites. -/
theorem root_vertices : vertices H r 0 = H r := by
  ext v
  simp [mem_vertices,edges]

/-- All measured sites are new at the root. -/
theorem root_front : front H r 0 = H r := by
  simp [front,earlier,root_vertices]

/-- All the earlier edges remain since the hyperedges are nonempty. -/
theorem edges_mono {k : ℕ} (hu : uniform H k) (t : ℕ) :
    edges H r t ⊆ edges H r (t+1) := by
  intro e he
  obtain ⟨v,hv⟩ : (H e).Nonempty :=
    Finset.card_pos.mp (by rw [hu e];omega)
  exact (mem_next H r).mpr ⟨v,(mem_vertices H r).mpr ⟨e,he,hv⟩,hv⟩

/-- A site reached at round t is still present after one more expansion. -/
theorem vertices_mono (t : ℕ) : vertices H r t ⊆ vertices H r (t+1) := by
  intro v hv
  obtain ⟨e,_,he⟩ := (mem_vertices H r).mp hv
  exact (mem_vertices H r).mpr ⟨e,(mem_next H r).mpr ⟨v,hv,he⟩,he⟩

/-- The earlier sites are a subset of the current ones. -/
theorem earlier_subset (t : ℕ) : earlier H r t ⊆ vertices H r t := by
  cases t with
  | zero => simp [earlier]
  | succ t => exact vertices_mono H r t

/-- Incident edges of previously reached sites have already been retained. -/
theorem earlier_edge {t : ℕ} {v : V} (h : v ∈ earlier H r t) {e : E} (he : v ∈ H e) :
    e ∈ edges H r t := by
  cases t with
  | zero => simp [earlier] at h
  | succ t => exact (mem_next H r).mpr ⟨v,h,he⟩

/-- Every parent of a new edge belongs to the current frontier. -/
theorem branch_front {t : ℕ} {e : E} (h : e ∈ branches H r t)
    {v : V} (hv : v ∈ vertices H r t) (he : v ∈ H e) : v ∈ front H r t :=
  Finset.mem_sdiff.mpr ⟨hv,fun h' => (Finset.mem_sdiff.mp h).2 (earlier_edge H r h' he)⟩

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
