/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Branches

@[expose] public section

/-!
# Separation and size of the two regular branches

Under the paper's girth bound, children have disjoint descendants,
and the two halves growing away from the central edge are disjoint.
This yields the vertex count on p. 8 of arXiv:2110.14206v3.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open SimpleGraph
open scoped ENat

variable {V : Type} {G : SimpleGraph V} {p k : ℕ} {u v w x : V}
variable [DecidableEq V] [G.LocallyFinite]

/-- The subtrees hanging from a single vertex have no shared sites. -/
theorem siblings (hg : LargeGirth G (k+1)) (u v : V) :
    (↑(children G u v) : Set V).PairwiseDisjoint fun w => branch G k v w := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  have hg' := hg.mono (Nat.le_succ k)
  obtain ⟨q,hq,qa,qn⟩ := branch_path hg' (mem_children.mp ha).2 hxa
  obtain ⟨r,hr,rb,rn⟩ := branch_path hg' (mem_children.mp hb).2 hxb
  have he := hg.unique hq hr (by omega)
  exact hab (qa.symm.trans ((congrArg Walk.snd he).trans rb))

/-- The halves on the left and right of one edge have disjoint vertex
sets. The girth comparison uses lengths at most `p` and `p+1`. -/
theorem halves (hg : LargeGirth G p) (a : G.Adj u v) :
    Disjoint (branch G p v u) (branch G p u v) := by
  rw [Finset.disjoint_left]
  intro x h₁ h₂
  have hn : x ≠ u := by
    rintro rfl
    exact parent_not_mem hg a h₂
  cases p with
  | zero => exact hn (Finset.mem_singleton.mp h₁)
  | succ k =>
    obtain ⟨w,hw,hx⟩ := (mem_branch_succ.mp h₁).resolve_left hn
    obtain ⟨hne,hadj⟩ := mem_children.mp hw
    obtain ⟨q,hq,qw,qn⟩ := branch_path (hg.mono (Nat.le_succ k)) hadj hx
    obtain ⟨r,hr,rv,rn⟩ := branch_path hg a h₂
    have he := hg.unique hq hr (by omega)
    exact hne (qw.symm.trans ((congrArg Walk.snd he).trans rv))

theorem root_not_below (hg : LargeGirth G k) (u v : V) :
    v ∉ (children G u v).biUnion (fun w => branch G k v w) := by
  intro h
  obtain ⟨_,hw,hv⟩ := Finset.mem_biUnion.mp h
  exact parent_not_mem hg (mem_children.mp hw).2 hv

/-- The total number of vertices on one side is `1+D+⋯+D^p`. -/
theorem branch_card {D : ℕ} (hg : LargeGirth G p) (hd : G.IsRegularOfDegree (D+1))
    (a : G.Adj u v) : (branch G p u v).card = ∑ i ∈ Finset.range (p+1), D^i := by
  induction p generalizing u v with
  | zero => simp [branch]
  | succ k ih =>
    have hg' := hg.mono (Nat.le_succ k)
    rw [branch,Finset.card_insert_of_notMem (root_not_below hg' u v),
      Finset.card_biUnion (siblings hg u v)]
    have he := Finset.sum_congr (s₂ := children G u v) rfl
      (fun w hw => ih hg' (mem_children.mp hw).2)
    rw [he, Finset.sum_const,children_card hd a,smul_eq_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_succ,pow_zero,Finset.mul_sum,mul_comm]

/-- All sites of the edge at the specified radius. -/
def sitesAt (G : SimpleGraph V) [G.LocallyFinite] (p : ℕ) (u v : V) : Finset V :=
  branch G p v u ∪ branch G p u v

/-- Exact vertex count of the effective neighbourhood in Fig. 2. -/
theorem sitesAt_card {D : ℕ} (hg : LargeGirth G p) (hd : G.IsRegularOfDegree (D+1))
    (a : G.Adj u v) : (sitesAt G p u v).card = 2 * ∑ i ∈ Finset.range (p+1), D^i := by
  rw [sitesAt,Finset.card_union_of_disjoint (halves hg a),branch_card hg hd a.symm,
    branch_card hg hd a,two_mul]

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
