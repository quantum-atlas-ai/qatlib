/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagTree

@[expose] public section

/-!
# Four addresses at each stored conjunction

Select either all leaves or no leaves in each of the two child
subtrees, and leave every other control unmatched. In particular
each ancestor of the tested join stores zero. This realizes a
four-column test on the actual code even far below its root.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.ForkInputs

open FlagTree FlagObstruction

variable {W : Type} [DecidableEq W] {T : FlagTree.Tree W} {j : Fork W}

/-- Disjoint sectors of one join. Its own wire is a work bit. -/
theorem sectors (hv : Valid T) (hj : j ∈ joins T) :
    Disjoint j.left j.right ∧ j.tip ∉ j.left ∧ j.tip ∉ j.right ∧
    j.tip ∈ wires T ∧ j.tip ∉ leaves T := by
  induction T with
  | leaf w => simp [joins] at hj
  | join w l r il ir =>
    obtain ⟨hl,hr,hd,hw,hw'⟩ := hv
    rw [joins,List.mem_cons,List.mem_append] at hj
    rw [leaves,wires,Finset.mem_insert,Finset.mem_union,Finset.mem_union]
    rcases hj with rfl|h|h
    · exact ⟨hd,hw,hw',Or.inl rfl,fun he =>
        he.elim (fun hi => hw (leaf_subset l hi)) (fun hi => hw' (leaf_subset r hi))⟩
    · obtain ⟨ha,hb,hc,hi,ho⟩ := il hl h
      exact ⟨ha,hb,hc,Or.inr (Or.inl hi),fun he =>
        he.elim ho (fun h' => Finset.disjoint_left.mp hd hi (leaf_subset r h'))⟩
    · obtain ⟨ha,hb,hc,hi,ho⟩ := ir hr h
      exact ⟨ha,hb,hc,Or.inr (Or.inr hi),fun he =>
        he.elim (fun h' => Finset.disjoint_left.mp hd (leaf_subset l h') hi) ho⟩

/-- Value on the stored tree when testing this join at a two-bit address. -/
def pattern (j : Fork W) (u : Pair) : Finset W :=
  (if u.1 && u.2 then {j.tip} else ∅) ∪
    (if u.1 then j.left else ∅) ∪ (if u.2 then j.right else ∅)

private theorem lacks {L R A : Finset W} (hd : Disjoint L R) (hr : R.Nonempty)
    (ha : A ⊆ L) : ¬ L ∪ R ⊆ A := by
  obtain ⟨i,hi⟩ := hr
  exact fun h => Finset.disjoint_left.mp hd (ha (h (Finset.mem_union_right _ hi))) hi

private theorem left_code {l r : FlagTree.Tree W} (w : W) {A : Finset W}
    (hd : Disjoint (leaves l) (leaves r)) (ha : A ⊆ leaves l) :
    code (.join w l r) A = code l A := by
  rw [code,ite_eq_right (lacks hd (has_leaf r) ha),blank (hd.symm.mono_right ha)]
  simp

private theorem right_code {l r : FlagTree.Tree W} (w : W) {A : Finset W}
    (hd : Disjoint (leaves l) (leaves r)) (ha : A ⊆ leaves r) :
    code (.join w l r) A = code r A := by
  have h : ¬ leaves l ∪ leaves r ⊆ A := by
    rw [Finset.union_comm]
    exact lacks hd.symm (has_leaf l) ha
  rw [code,ite_eq_right h,blank (hd.mono_right ha)]
  simp

/-- The four tests come from data labels, without setting any work
wire independently of the computed conjunctions. -/
theorem realize (hv : Valid T) (hj : j ∈ joins T) (u : Pair) :
    ∃ a : Address T, code T a.val = pattern j u := by
  induction T with
  | leaf w => simp [joins] at hj
  | join w l r il ir =>
    obtain ⟨hl,hr,hd,hw,hw'⟩ := hv
    have hg := hd.mono (leaf_subset l) (leaf_subset r)
    rw [joins,List.mem_cons,List.mem_append] at hj
    rcases hj with rfl|h|h
    · rcases u with ⟨a,b⟩
      cases a <;> cases b
      · refine ⟨⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩,?_⟩
        simp [blank (Finset.disjoint_empty_right (leaves (.join w l r))),pattern]
      · refine ⟨⟨leaves r,Finset.mem_powerset.mpr (by rw [leaves]; exact Finset.subset_union_right)⟩,?_⟩
        rw [right_code w hg (Finset.Subset.refl _),full (Finset.Subset.refl _)]
        simp [pattern]
      · refine ⟨⟨leaves l,Finset.mem_powerset.mpr (by rw [leaves]; exact Finset.subset_union_left)⟩,?_⟩
        rw [left_code w hg (Finset.Subset.refl _),full (Finset.Subset.refl _)]
        simp [pattern]
      · refine ⟨⟨leaves (.join w l r),Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩,?_⟩
        rw [full (Finset.Subset.refl _)]
        simp [wires,pattern]
    · obtain ⟨a,ha⟩ := il hl h
      have hu := Finset.mem_powerset.mp a.property
      refine ⟨⟨a.val,Finset.mem_powerset.mpr (by rw [leaves]; exact hu.trans Finset.subset_union_left)⟩,?_⟩
      exact (left_code w hg hu).trans ha
    · obtain ⟨a,ha⟩ := ir hr h
      have hu := Finset.mem_powerset.mp a.property
      refine ⟨⟨a.val,Finset.mem_powerset.mpr (by rw [leaves]; exact hu.trans Finset.subset_union_right)⟩,?_⟩
      exact (right_code w hg hu).trans ha

end Qatlib.Papers.RiemannQITE25.MainResults.ForkInputs
