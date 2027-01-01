/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Ports
import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# The degree attained at every original site

The number of ports is fixed by the target degree, even when no
additional incidences are needed at a given site.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Function Sum

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {k D : ℕ} (H : E → Finset V)

/-- Label embedding for new incidences at one old vertex. -/
def atPort (v : V) : Fin (D+1) ↪ Labels E V D :=
  ⟨fun j => inr (v,j),by intro i j h;simpa using h⟩

/-- The new star is the old star plus the prescribed vacant ports. -/
theorem star_attach (k D : ℕ) (v : V) :
    starAt (attach H k D) (inl v) =
      (starAt H v).map Embedding.inl ∪
        (Finset.univ.filter fun j : Fin (D+1) => j.val < D+1 - (starAt H v).card).map
          (atPort v) := by
  ext f
  rw [mem_starAt]
  cases f with
  | inl e => simp [attach,Finset.mem_map,atPort,mem_starAt]
  | inr i =>
    obtain ⟨u,j⟩ := i
    by_cases h : v = u
    · subst u
      simp [core_port,Finset.mem_map,atPort,vacant]
    · simp [core_port,Finset.mem_map,atPort,h]

/-- Old vertices reach the common target exactly. -/
theorem saturate (k : ℕ) (h : capped H D) (v : V) :
    (starAt (attach H k D) (inl v)).card = D+1 := by
  rw [star_attach,Finset.card_union_of_disjoint,Finset.card_map,Finset.card_map,
    Fin.card_filter_val_lt]
  · have := h v
    omega
  · rw [Finset.disjoint_left]
    rintro e he hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hf
    contradiction

/-- All remaining sites have at most one incident edge. -/
theorem attach_bound (k : ℕ) (h : capped H D) : capped (attach H k D) D := by
  rintro (v|⟨i,s⟩)
  · exact (saturate H k h v).le
  · have hs : starAt (attach H k D) (inr (i,s)) ⊆ {inr i} :=
      fun f hf => Finset.mem_singleton.mpr (private_port H i s f ((mem_starAt _).mp hf))
    apply (Finset.card_le_card hs).trans
    rw [Finset.card_singleton]
    omega

/-- One explicit layer gives the required simultaneous filling. -/
theorem fill (k : ℕ) (h : capped H D) :
    Fill H (attach H k D) Embedding.inl Embedding.inl D where
  toPendant := pendant H k D
  exact_degree := saturate H k h
  space := by
    rintro (e|i) hn v hv
    · exact (hn ⟨e,rfl⟩).elim
    · obtain ⟨hi,rfl⟩ := (core_port H i v).mp hv
      unfold vacant at hi
      omega

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
