/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Tree

@[expose] public section

/-!
# Attaching fresh private branches without shortening old paths

The graph can have any finite set of edge labels. New edges meet at most
one old site. Each new site sees at most one edge in this expansion step.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

variable {V E W F : Type} {H : E → Finset V} {A : F → Finset W}
  {ι : V ↪ W} {σ : E ↪ F}

/-- One extension of a hypergraph by pendant edges and private sites. -/
structure Pendant (H : E → Finset V) (A : F → Finset W) (ι : V ↪ W) (σ : E ↪ F) : Prop where
  /-- The old edge incidences are preserved. -/
  old : ∀ e, A (σ e) = (H e).map ι
  /-- A new edge has at most one old endpoint. -/
  single : ∀ {e}, e ∉ Set.range σ → ∀ {v w}, ι v ∈ A e → ι w ∈ A e → v = w
  /-- Every new site belongs to at most one edge. -/
  leaf : ∀ {v}, v ∉ Set.range ι → ∀ {e f}, v ∈ A e → v ∈ A f → e = f

namespace Pendant

variable (P : Pendant H A ι σ)
include P

/-- Membership of an old site in an old edge is unchanged. -/
theorem incident {e : E} {v : V} : ι v ∈ A (σ e) ↔ v ∈ H e := by
  rw [P.old,Finset.mem_map']

/-- Every endpoint of an old edge comes from the smaller graph. -/
theorem origin {e : E} {v : W} (hv : v ∈ A (σ e)) : v ∈ Set.range ι := by
  rw [P.old,Finset.mem_map] at hv
  obtain ⟨w,_,rfl⟩ := hv
  exact ⟨w,rfl⟩

variable [DecidableEq W] [Fintype F] [DecidableEq F] (r : E)

/-- An old site reached along a new edge was reached earlier. -/
theorem seen {e : F} (he : e ∉ Set.range σ) {v : V} (hv : ι v ∈ A e)
    {t : ℕ} (ht : e ∈ edges A (σ r) t) : ι v ∈ earlier A (σ r) t := by
  induction t with
  | zero =>
    have h : e = σ r := by simpa [edges] using ht
    exact (he ⟨r,h.symm⟩).elim
  | succ t ih =>
    obtain ⟨w,hw,hwe⟩ := (mem_next _ _).mp ht
    by_cases h : w ∈ Set.range ι
    · obtain ⟨u,rfl⟩ := h
      rw [P.single he hv hwe]
      exact hw
    · obtain ⟨f,hf,hwf⟩ := (mem_vertices _ _).mp hw
      have hef := P.leaf h hwf hwe
      exact earlier_subset _ _ _ (ih (hef ▸ hf))

variable [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Distances from an original edge to original sites are preserved. -/
theorem vertex (t : ℕ) (v : V) : ι v ∈ vertices A (σ r) t ↔ v ∈ vertices H r t := by
  induction t generalizing v with
  | zero => rw [root_vertices,root_vertices,P.incident]
  | succ t ih =>
    constructor
    · intro h
      obtain ⟨e,he,hve⟩ := (mem_vertices _ _).mp h
      by_cases h : e ∈ Set.range σ
      · obtain ⟨f,rfl⟩ := h
        obtain ⟨w,hw,hwf⟩ := (mem_next _ _).mp he
        obtain ⟨u,rfl⟩ := P.origin hwf
        exact (mem_vertices _ _).mpr ⟨f,
          (mem_next _ _).mpr ⟨u,(ih u).mp hw,P.incident.mp hwf⟩,P.incident.mp hve⟩
      · exact vertices_mono _ _ _ ((ih v).mp (P.seen r h hve he))
    · intro h
      obtain ⟨f,hf,hvf⟩ := (mem_vertices _ _).mp h
      obtain ⟨u,hu,huf⟩ := (mem_next _ _).mp hf
      exact (mem_vertices _ _).mpr ⟨σ f,
        (mem_next _ _).mpr ⟨ι u,(ih u).mpr hu,P.incident.mpr huf⟩,P.incident.mpr hvf⟩

/-- Distances between old edge labels are preserved. -/
theorem edge (t : ℕ) (e : E) : σ e ∈ edges A (σ r) t ↔ e ∈ edges H r t := by
  cases t with
  | zero => simp [edges]
  | succ t =>
    rw [mem_next,mem_next]
    constructor
    · rintro ⟨w,hw,hwe⟩
      obtain ⟨v,rfl⟩ := P.origin hwe
      exact ⟨v,(P.vertex r t v).mp hw,P.incident.mp hwe⟩
    · rintro ⟨v,hv,hve⟩
      exact ⟨ι v,(P.vertex r t v).mpr hv,P.incident.mpr hve⟩

end Pendant

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
