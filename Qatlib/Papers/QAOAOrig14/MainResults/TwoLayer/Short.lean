/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Decomposition

@[expose] public section

/-!
# The exceptional vertices in the depth-two calculation

On page 10 a triangle, a square or a pentagon can spoil the tree at an
edge. Count their vertex supports, allowing additional chords. Multiple
cycles with the same support need be charged only once.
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

variable (G)

/-- Vertex sets traced by a simple cycle of length three, four or five.
The extra inequalities exclude repeated nonconsecutive vertices. -/
def Short (S : Finset V) : Prop :=
  (∃ a b c, S = {a,b,c} ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) ∨
  (∃ a b c d, S = {a,b,c,d} ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
    a ≠ c ∧ b ≠ d) ∨
  (∃ a b c d e, S = {a,b,c,d,e} ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
    G.Adj d e ∧ G.Adj e a ∧ a ≠ c ∧ b ≠ d ∧ c ≠ e ∧ d ≠ a ∧ e ≠ b)

/-- A root avoiding all three kinds of short cycle. -/
def Safe (u : V) : Prop := ∀ S : Finset V, Short G S → u ∉ S

variable {G} {u a b c d : V}

/-- Every exceptional support has at most five vertices. -/
theorem Short.card {S : Finset V} (h : Short G S) : S.card ≤ 5 := by
  rcases h with ⟨a,b,c,rfl,_⟩ | ⟨a,b,c,d,rfl,_⟩ | ⟨a,b,c,d,e,rfl,_⟩
  · simpa using (List.toFinset_card_le (l := [a,b,c])).trans (show 3 ≤ 5 by decide)
  · simpa using (List.toFinset_card_le (l := [a,b,c,d])).trans (show 4 ≤ 5 by decide)
  · simpa using (List.toFinset_card_le (l := [a,b,c,d,e]))

/-- A two-edge detour cannot close directly to a safe root. -/
theorem Safe.tri (h : Safe G u) (ha : G.Adj u a) (hb : G.Adj a b)
    (hu : G.Adj b u) : False :=
  h {u,a,b} (Or.inl ⟨u,a,b,rfl,ha,hb,hu⟩) (by simp)

/-- Two distinct routes of length two cannot meet away from a safe root. -/
theorem Safe.square (h : Safe G u) (ha : G.Adj u a) (hb : G.Adj a b)
    (hc : G.Adj b c) (hu : G.Adj c u) (hne : u ≠ b) (hd : a ≠ c) : False :=
  h {u,a,b,c} (Or.inr (Or.inl ⟨u,a,b,c,rfl,ha,hb,hc,hu,hne,hd⟩)) (by simp)

/-- The two depth-two arms across an edge cannot meet in a new vertex. -/
theorem Safe.pentagon (h : Safe G u) (ha : G.Adj u a) (hb : G.Adj a b)
    (hc : G.Adj b c) (hd : G.Adj c d) (hu : G.Adj d u)
    (h₁ : u ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ d) (h₄ : c ≠ u) (h₅ : d ≠ a) : False :=
  h {u,a,b,c,d} (Or.inr (Or.inr
    ⟨u,a,b,c,d,rfl,ha,hb,hc,hd,hu,h₁,h₂,h₃,h₄,h₅⟩)) (by simp)

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
