/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Collision
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Discard
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Approximation

@[expose] public section

/-!
# Common certificates in the original tuple data

A small family of s labels with at most ks distinct original sites
witnesses every failed rooted tree test and every repeated tuple.
Projecting private replacements back to their original coordinates
can only reduce the number of distinct sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Regular
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {k D : ℕ}
  (T : E → Fin (k+1) → V)

/-- Collapse private placeholder sites back onto their tuple coordinates. -/
def collapse : Blocks V E k → V
  | .inl v => v
  | .inr (e,i) => T e i

omit [DecidableEq E] in
/-- Every original tuple coordinate has a preimage in its processed edge. -/
theorem represented (D : ℕ) (e : E) (v : V) (hv : v ∈ support T e) :
    ∃ w ∈ trim T D e, collapse T w = v := by
  by_cases h : kept T D e
  · exact ⟨.inl v,(real_incidence _ _ _).mpr ⟨h,hv⟩,rfl⟩
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    refine ⟨.inr (e,i),?_,rfl⟩
    rw [trim,ite_eq_right h]
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- Collapsing private blocks cannot increase distinct site counts. -/
theorem collapse_card (D : ℕ) (S : Finset E) :
    (S.biUnion (support T)).card ≤ (S.biUnion (trim T D)).card := by
  have h : S.biUnion (support T) ⊆ (S.biUnion (trim T D)).image (collapse T) := by
    intro v hv
    obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨w,hw,rfl⟩ := represented T D e v hve
    exact Finset.mem_image.mpr ⟨w,Finset.mem_biUnion.mpr ⟨e,he,hw⟩,rfl⟩
  exact (Finset.card_le_card h).trans Finset.card_image_le

/-- Labels in small collections with fewer vertices than a tree. -/
def clusters (R : ℕ) := Finset.univ.filter fun e =>
  ∃ S : Finset E, e ∈ S ∧ S.card ≤ R ∧ (S.biUnion (support T)).card ≤ S.card * k

/-- Every failed tree test admits a witness of size bounded by one
fixed ball, uniform in the number of vertices. -/
theorem faults_subset (D p : ℕ) :
    faults (trim T D) p ⊆ clusters T (((k+1)*(D+1))^p) := by
  intro r hr
  obtain ⟨S,hs,hb,hc⟩ := witness r (trim_width T D) (trim_degree T D)
    (show ¬TreeAt (trim T D) r p from (Finset.mem_filter.mp hr).2)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,S,hs,hb,(collapse_card T D S).trans hc⟩

/-- A repeated tuple is itself a one-label witness. -/
theorem repeated_subset {R : ℕ} (hr : 1 ≤ R) : degenerate T ⊆ clusters T R := by
  intro e he
  have hn := (Finset.mem_filter.mp he).2
  have hle := width T e
  have h : (support T e).card ≤ k := by
    by_contra! h
    have heq : (Finset.univ.image (T e)).card = (Finset.univ : Finset (Fin (k+1))).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact hle.antisymm h
    have hi := Finset.card_image_iff.mp heq
    exact hn (fun _ _ heq => hi (Finset.mem_univ _) (Finset.mem_univ _) heq)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,{e},by simp,by simpa using hr,?_⟩
  simpa using h

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
