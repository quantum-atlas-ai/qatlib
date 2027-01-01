/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# Non-backtracking branches at an oriented edge

The branches in Sect. 4.1 of arXiv:2110.14206v3 are formed by
repeatedly excluding the immediate predecessor. Girth greater than
`2p+1` makes the walks of interest simple and prevents collisions.
The definition here selects vertices, without claiming that every
edge between selected vertices belongs to the circuit's cone.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open SimpleGraph
open scoped ENat

variable {V : Type} {G : SimpleGraph V} {p k : ℕ} {u v w x : V}

/-- The girth hypothesis with infinity allowed for an acyclic graph. -/
abbrev LargeGirth (G : SimpleGraph V) (p : ℕ) : Prop :=
  (↑(2*p+1 : ℕ) : ℕ∞) < G.egirth

theorem largeGirth_of_girth (h : 2*p+1 < G.girth) : LargeGirth G p :=
  lt_of_lt_of_le (by exact_mod_cast h) G.natCast_girth_le_egirth

theorem LargeGirth.mono (h : LargeGirth G p) (hk : k ≤ p) : LargeGirth G k :=
  lt_of_le_of_lt (by exact_mod_cast (show 2*k+1 ≤ 2*p+1 by omega)) h

/-- Two short paths with common endpoints must be the same. -/
theorem LargeGirth.unique (h : LargeGirth G p) {a b : G.Walk u v}
    (ha : a.IsPath) (hb : b.IsPath) (hl : a.length + b.length ≤ 2*p+1) : a = b := by
  by_contra hn
  obtain ⟨_,_,_,c,hc,hcl⟩ := ha.exists_isCycle_length_le_add_of_ne hb hn
  exact h.not_ge (hc.egirth_le_length.trans (by exact_mod_cast hcl.trans hl))

variable [DecidableEq V] [G.LocallyFinite]

/-- Neighbours of `v` other than its parent `u`. -/
def children (G : SimpleGraph V) [G.LocallyFinite] (u v : V) :=
  (G.neighborFinset v).erase u

theorem mem_children : w ∈ children G u v ↔ w ≠ u ∧ G.Adj v w := by
  rw [children,Finset.mem_erase,G.mem_neighborFinset]

theorem children_card {D : ℕ} (hd : G.IsRegularOfDegree (D+1)) (ha : G.Adj u v) :
    (children G u v).card = D := by
  rw [children,Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr ha.symm),
    card_neighborFinset_eq_degree, hd.degree_eq, Nat.add_sub_cancel]

/-- Vertices up to the given depth beginning at `v` and avoiding an
immediate return to `u` at every step. -/
def branch (G : SimpleGraph V) [G.LocallyFinite] : ℕ → V → V → Finset V
  | 0, _, v => {v}
  | k+1, u, v => insert v ((children G u v).biUnion fun w => branch G k v w)

theorem mem_branch_succ :
    x ∈ branch G (k+1) u v ↔ x = v ∨ ∃ w ∈ children G u v, x ∈ branch G k v w := by
  rw [branch,Finset.mem_insert,Finset.mem_biUnion]

theorem root_mem (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ) (u v : V) :
    v ∈ branch G k u v := by cases k <;> simp [branch]

omit [G.LocallyFinite] in
private theorem cannot_return (hg : LargeGirth G (k+1)) (a : G.Adj u v)
    {w : G.Walk v x} (hw : w.IsPath) (hs : w.snd ≠ u) (hl : w.length ≤ k+1) :
    u ∉ w.support := by
  intro hu
  have he : w.takeUntil u hu = Walk.cons a.symm Walk.nil := by
    apply hg.unique (hw.takeUntil hu) (Walk.IsPath.nil.cons (by simpa using a.symm.ne))
    have h := (w.length_takeUntil_le_length hu).trans hl
    rw [Walk.length_cons,Walk.length_nil]
    omega
  apply hs
  rw [← Walk.snd_takeUntil a.ne w hu,he,Walk.snd_cons]

/-- Every vertex in the branch has a simple path from the parent.
Its first edge and length are explicit. -/
theorem branch_path (hg : LargeGirth G k) (a : G.Adj u v) (hx : x ∈ branch G k u v) :
    ∃ w : G.Walk u x, w.IsPath ∧ w.snd = v ∧ w.length ≤ k+1 := by
  induction k generalizing u v with
  | zero =>
    have he : x = v := Finset.mem_singleton.mp hx
    subst x
    exact ⟨Walk.cons a Walk.nil,Walk.IsPath.nil.cons (by simpa using a.ne),rfl,le_rfl⟩
  | succ k ih =>
    rcases mem_branch_succ.mp hx with rfl | ⟨w,hw,hx⟩
    · exact ⟨Walk.cons a Walk.nil,Walk.IsPath.nil.cons (by simpa using a.ne),rfl,
        by simp⟩
    obtain ⟨hne,hadj⟩ := mem_children.mp hw
    obtain ⟨q,hq,hs,hl⟩ := ih (hg.mono (by omega)) hadj hx
    have hu := cannot_return hg a hq (hs ▸ hne) hl
    exact ⟨Walk.cons a q,hq.cons hu,Walk.snd_cons _ _,by rw [Walk.length_cons]; omega⟩

theorem parent_not_mem (hg : LargeGirth G k) (a : G.Adj u v) : u ∉ branch G k u v := by
  intro hu
  obtain ⟨w,hw,hs,-⟩ := branch_path hg a hu
  have hn := Walk.isPath_iff_nil.mp hw
  cases hn
  exact a.ne hs

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
