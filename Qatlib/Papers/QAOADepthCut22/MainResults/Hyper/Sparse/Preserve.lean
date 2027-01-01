/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Branches

@[expose] public section

/-!
# The old tree neighborhoods survive each pendant extension
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Regular

variable {V E W F : Type} {H : E → Finset V} {A : F → Finset W}
  {ι : V ↪ W} {σ : E ↪ F}
  [DecidableEq W] [Fintype F] [DecidableEq F]
  [DecidableEq V] [Fintype E] [DecidableEq E] {p t D : ℕ}

namespace Pendant

variable (P : Pendant H A ι σ) (r : E)
include P

/-- The first appearance time of each old endpoint is unchanged. -/
theorem frontier (t : ℕ) (v : V) : ι v ∈ front A (σ r) t ↔ v ∈ front H r t := by
  rw [front,front,Finset.mem_sdiff,Finset.mem_sdiff,P.vertex]
  cases t <;> simp [earlier,P.vertex]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- An old endpoint on the frontier is reached through an old edge. -/
theorem old_parent {v : V} (hv : ι v ∈ front A (σ r) t) {f : F}
    (hf : f ∈ edges A (σ r) t) (hfv : ι v ∈ A f) : f ∈ Set.range σ := by
  by_contra h
  exact (Finset.mem_sdiff.mp hv).2 (P.seen r h hfv hf)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A new edge reaching an old layer cannot have a private leaf as
the endpoint by which the edge was reached. -/
theorem old_endpoint {f : F} (hf : f ∈ branches A (σ r) t) {v : W}
    (hv : v ∈ vertices A (σ r) t) (hfv : v ∈ A f) : v ∈ Set.range ι := by
  by_contra h
  obtain ⟨g,hg,hgv⟩ := (mem_vertices _ _).mp hv
  exact (Finset.mem_sdiff.mp hf).2 ((P.leaf h hgv hfv) ▸ hg)

/-- Arbitrarily many fresh private branches cannot create incidence
collisions at the original root. -/
theorem tree (T : TreeAt H r p) : TreeAt A (σ r) p where
  site := by
    intro t ht v hv e f he hev hf hfv
    by_cases h : v ∈ Set.range ι
    · obtain ⟨v,rfl⟩ := h
      obtain ⟨i,rfl⟩ := P.old_parent r hv he hev
      obtain ⟨j,rfl⟩ := P.old_parent r hv hf hfv
      exact congrArg σ (T.site ht ((P.frontier r t v).mp hv)
        ((P.edge r t i).mp he) (P.incident.mp hev) ((P.edge r t j).mp hf) (P.incident.mp hfv))
    · exact P.leaf h hev hfv
  edge := by
    intro t ht e he v w hv hev hw hew
    obtain ⟨u,rfl⟩ := P.old_endpoint r he hv hev
    obtain ⟨z,rfl⟩ := P.old_endpoint r he hw hew
    by_cases h : e ∈ Set.range σ
    · obtain ⟨i,rfl⟩ := h
      have hi : i ∈ branches H r t := by
        simpa only [branches, Finset.mem_sdiff, P.edge] using he
      exact congrArg ι (T.edge ht hi ((P.vertex r t u).mp hv) (P.incident.mp hev)
        ((P.vertex r t z).mp hw) (P.incident.mp hew))
    · exact congrArg ι (P.single h hev hew)

end Pendant

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
