/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Width

@[expose] public section

/-!
# How many other edge readouts can share wires?

Count the marked edge and two directed branch sets. This proof also
covers short cycles and nonregular graphs and saves one unit over
the coefficient in Eq. (29).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph

variable {G : SimpleGraph V} [G.LocallyFinite]


variable {D : ℕ} (hd : ∀ x, G.degree x ≤ D+1)

include hd in
/-- Including the incoming edge, a branch contributes at most the
geometric sum of the possible numbers of nonbacktracking children. -/
theorem descending_bound (h : G.Adj u v) (p : ℕ) :
    (downward G p u v).card + 1 ≤ widthSum D p := by
  induction p generalizing u v with
  | zero => simp [downward,widthSum]
  | succ p ih =>
    rw [downward,width_step]
    apply Nat.add_le_add_right
    refine Finset.card_biUnion_le.trans ?_
    have hs := Finset.sum_le_sum (s := children G u v) (fun w hw =>
      (Finset.card_insert_le s(v,w) (downward G p v w)).trans
        (ih (mem_children.mp hw).2))
    rw [Finset.sum_const,smul_eq_mul] at hs
    exact hs.trans (Nat.mul_le_mul_right _ (child_bound hd h))

include hd in
/-- Each edge has at most the stated number of potentially interacting
edge terms, before any covariance estimate. -/
theorem edges_bound (h : G.Adj u v) (p : ℕ) :
    (treeEdges G p u v).card + 1 ≤ 2 * widthSum D p := by
  rw [treeEdges,two_mul]
  have he := Finset.card_insert_le s(u,v) (downward G p v u ∪ downward G p u v)
  have h₁ := Finset.card_union_le (downward G p v u) (downward G p u v)
  have h₂ := descending_bound hd h p
  have h₃ := descending_bound hd h.symm p
  omega

private theorem near_root {w a : V} (h : w ∈ sitesAt G p u v)
    (ha : G.edist w a ≤ p) : a ∈ sitesAt G (2*p) u v := by
  have hs (b : V) (hb : G.edist w b ≤ p) : G.edist a b ≤ ↑(2*p) := by
    refine (G.edist_triangle (v := w)).trans ?_
    rw [G.edist_comm,two_mul,Nat.cast_add]
    exact add_le_add ha hb
  exact sitesAt_iff.mpr ((sitesAt_iff.mp h).imp (hs _) (hs _))

/-- If a second edge is outside the counted set, the two radius-p
operator supports are disjoint. -/
theorem separated {a b : V} (ha : G.Adj a b)
    (hn : s(a,b) ∉ treeEdges G (2*p+1) u v) :
    Disjoint (sitesAt G p u v) (sitesAt G p a b) := by
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  rcases sitesAt_iff.mp hw' with h|h
  · exact hn (incident (near_root hw h) ha)
  · apply hn
    rw [Sym2.eq_swap]
    exact incident (near_root hw h) ha.symm

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
