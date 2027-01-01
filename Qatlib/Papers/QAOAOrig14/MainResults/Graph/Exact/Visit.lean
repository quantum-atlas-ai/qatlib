/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Label

@[expose] public section

/-!
# Reading the two sides of a marked edge from adjacency lists
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
variable {D : ℕ} {u v : V}

/-- A local visit stores two finite sets and the count of recursive
visits made while producing them. -/
abbrev Trace (V : Type) := Finset V × Finset (Sym2 V) × ℕ

/-- One call per child. Store the child's three outputs together
before proceeding to the rest of the adjacency list. -/
def collectChildren (f : V → Trace V) : List V → Trace V
  | [] => (∅,∅,0)
  | v :: vs =>
    let a := f v
    let b := collectChildren f vs
    (a.1 ∪ b.1,a.2.1 ∪ b.2.1,a.2.2 + b.2.2)

/-- A single pass retrieves both unions and the cost sum, independent
of which ordering of the neighborhood is used. -/
theorem collect_spec (f : V → Trace V) (s : Finset V) :
    collectChildren f s.toList =
      (s.biUnion fun v => (f v).1,s.biUnion fun v => (f v).2.1,
       ∑ v ∈ s, (f v).2.2) := by
  have go (l : List V) (hl : l.Nodup) :
      collectChildren f l =
        (l.toFinset.biUnion fun v => (f v).1,l.toFinset.biUnion fun v => (f v).2.1,
         ∑ v ∈ l.toFinset, (f v).2.2) := by
    induction l with
    | nil => simp [collectChildren]
    | cons v vs ih =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
      have h : v ∉ vs.toFinset := by simpa using hn
      simp only [collectChildren,ih ht,List.toFinset_cons,Finset.biUnion_insert,
        Finset.sum_insert h]
  simpa only [Finset.toList_toFinset] using go s.toList (Finset.nodup_toList s)

/-- A trace of one bounded-depth traversal. Store its vertices,
its edges and its total number of recursive node visits.
A non-leaf visit reads one adjacency list. -/
def visit (G : SimpleGraph V) [G.LocallyFinite] :
    ℕ → V → V → Finset V × Finset (Sym2 V) × ℕ
  | 0,_,v => ({v},∅,1)
  | p+1,u,v =>
    let r := collectChildren (fun w =>
      let z := visit G p v w
      (z.1,insert s(v,w) z.2.1,z.2.2)) (children G u v).toList
    (insert v r.1,r.2.1,r.2.2+1)

/-- The visit trace gives exactly the sites and the preparation edges
needed by the circuit cone. No girth hypothesis is needed. -/
theorem visit_data (p : ℕ) (u v : V) :
    (visit G p u v).1 = branch G p u v ∧
    (visit G p u v).2.1 = downward G p u v := by
  induction p generalizing u v with
  | zero => exact ⟨rfl,rfl⟩
  | succ p ih =>
    simp only [visit,collect_spec,branch,downward,(ih _ _).1,(ih _ _).2,and_self]

variable (hd : ∀ i, G.degree i ≤ D+1)
include hd in
/-- Bound the actual number of visits before merging repetitions.
Cycles and intersecting branches therefore do not require any
unproved bound on the work saved by deduplication. -/
theorem visit_count (h : G.Adj u v) (p : ℕ) :
    (visit G p u v).2.2 ≤ widthSum D p := by
  induction p generalizing u v with
  | zero => simp [visit,widthSum]
  | succ p ih =>
    have hs := Finset.sum_le_sum (s := children G u v) fun w hw =>
      ih (mem_children.mp hw).2
    rw [Finset.sum_const,smul_eq_mul] at hs
    rw [width_step]
    simp only [visit,collect_spec]
    exact Nat.add_le_add_right (hs.trans
      (Nat.mul_le_mul_right _ (child_bound hd h))) 1

/-- Traverse the two sides of one oriented marked edge. -/
def gather (G : SimpleGraph V) [G.LocallyFinite] (p : ℕ) (u v : V) :=
  let l := visit G p v u
  let r := visit G p u v
  (l.1 ∪ r.1,insert s(u,v) (l.2.1 ∪ r.2.1),l.2.2+r.2.2)

/-- The combined data agree with the actual clipped graph. -/
theorem gather_data (p : ℕ) (u v : V) :
    (gather G p u v).1 = sitesAt G p u v ∧
    (gather G p u v).2.1 = treeEdges G p u v := by
  simp only [gather,sitesAt,treeEdges,(visit_data _ _ _).1,(visit_data _ _ _).2,and_self]

include hd in
/-- At most twice the geometric sum of Eq. (26) visits per edge,
including all leaves. Each adjacency list has at most D+1 entries. -/
theorem gather_count (h : G.Adj u v) (p : ℕ) :
    (gather G p u v).2.2 ≤ 2 * widthSum D p := by
  rw [two_mul]
  exact Nat.add_le_add (visit_count hd h.symm p) (visit_count hd h p)

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
