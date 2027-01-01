/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Expansion

@[expose] public section

/-!
# A bounded-size witness for a failed rooted tree test
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Regular

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
  {k D p t : ℕ} {H : E → Finset V} (r : E) (hu : uniform H k)
include hu

/-- A ball that attains its vertex bound at each radius has no
colliding parents or repeated children. -/
theorem tree_of_tight (h : ∀ t ≤ p, (edges H r t).card * k < (vertices H r t).card) :
    TreeAt H r p where
  site := by
    intro t ht v hv e f he hev hf hfv
    cases t with
    | zero =>
      have he' : e = r := by simpa [edges] using he
      have hf' : f = r := by simpa [edges] using hf
      exact he'.trans hf'.symm
    | succ t =>
      have hn : v ∉ vertices H r t := (Finset.mem_sdiff.mp hv).2
      have he' : e ∈ branches H r t :=
        Finset.mem_sdiff.mpr ⟨he,fun hem => hn ((mem_vertices _ _).mpr ⟨e,hem,hev⟩)⟩
      have hf' : f ∈ branches H r t :=
        Finset.mem_sdiff.mpr ⟨hf,fun hfm => hn ((mem_vertices _ _).mpr ⟨f,hfm,hfv⟩)⟩
      by_contra hi
      exact Finset.disjoint_left.mp (full_children r hu (h _ ht) he').2
        (Finset.mem_sdiff.mpr ⟨hev,hn⟩)
        (Finset.mem_biUnion.mpr ⟨f,Finset.mem_erase.mpr ⟨Ne.symm hi,hf'⟩,
          Finset.mem_sdiff.mpr ⟨hfv,hn⟩⟩)
  edge := by
    intro t ht e he v w hv hve hw hwe
    have hs : children H r t e ⊆ (H e).erase v := by
      intro z hz
      obtain ⟨hz',hn⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hv),hz'⟩
    have eq := Finset.eq_of_subset_of_card_le hs (by
      rw [Finset.card_erase_of_mem hve,hu e,(full_children r hu (h _ ht) he).1];omega)
    by_contra hi
    have hmem : w ∈ children H r t e := eq.symm ▸ Finset.mem_erase.mpr ⟨Ne.symm hi,hwe⟩
    exact (Finset.mem_sdiff.mp hmem).2 hw

/-- Every exceptional root is contained in a small family of clauses
whose combined site count drops below the acyclic cardinality. -/
theorem witness (hd : capped H D) (ht : ¬TreeAt H r p) :
    ∃ S : Finset E, r ∈ S ∧ S.card ≤ ((k+1)*(D+1))^p ∧
      (S.biUnion H).card ≤ S.card * k := by
  have h : ¬∀ t ≤ p, (edges H r t).card * k < (vertices H r t).card :=
    fun hh => ht (tree_of_tight r hu hh)
  push Not at h
  obtain ⟨t,ht,h⟩ := h
  have hrt : r ∈ edges H r t := by
    clear h ht
    induction t with
    | zero => simp [edges]
    | succ t ih => exact edges_mono _ _ hu _ ih
  refine ⟨edges H r t,hrt,(Sparse.edge_volume r hu hd t).trans ?_,h⟩
  exact Nat.pow_le_pow_right (by positivity) ht

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
