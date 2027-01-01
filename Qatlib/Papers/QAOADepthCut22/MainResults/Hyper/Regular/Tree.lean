/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Layers

@[expose] public section

/-!
# The tree condition at one clause

Each first visit in the incidence expansion has a unique parent.
This is a condition at a specified center only, through exactly
the rounds used by the circuit. Other neighborhoods may contain
arbitrary collisions or short cycles.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
variable {H : E → Finset V} {r : E} {k D p t : ℕ}

/-- The local tree requirement through p rounds from r. -/
structure TreeAt (H : E → Finset V) (r : E) (p : ℕ) : Prop where
  /-- Each newly discovered site belongs to one retained edge. -/
  site : ∀ {t}, t ≤ p → ∀ {v}, v ∈ front H r t →
    ∀ {e f}, e ∈ edges H r t → v ∈ H e → f ∈ edges H r t → v ∈ H f → e = f
  /-- Each newly discovered edge contains one previously reached site. -/
  edge : ∀ {t}, t < p → ∀ {e}, e ∈ branches H r t →
    ∀ {v w}, v ∈ vertices H r t → v ∈ H e → w ∈ vertices H r t → w ∈ H e → v = w

/-- In particular, the global condition in Theorem 2 implies the
local condition at every center. -/
theorem tree_of_girth (hu : uniform H k) (hg : largeGirth H p) (r : E) :
    TreeAt H r p where
  site ht _ hv := unique_edge hu hg ht hv
  edge ht _ he := unique_site hu hg ht he

namespace TreeAt

variable (T : TreeAt H r p) (ht : t < p)
include T ht

/-- The old sites seen by a new edge consist just of its parent.
Deleting the parent leaves precisely its new sites. -/
theorem partition {e : E} {v : V} (he : e ∈ branches H r t)
    (hv : v ∈ vertices H r t) (hve : v ∈ H e) :
    H e ∩ vertices H r t = {v} ∧ children H r t e = (H e).erase v := by
  constructor
  · ext w
    rw [Finset.mem_inter,Finset.mem_singleton]
    exact ⟨fun h => T.edge ht he h.2 h.1 hv hve,by rintro rfl;exact ⟨hve,hv⟩⟩
  · ext w
    rw [children,Finset.mem_sdiff,Finset.mem_erase]
    exact ⟨fun h => ⟨fun h' => h.2 (h' ▸ hv),h.1⟩,
      fun h => ⟨h.2,fun hw => h.1 (T.edge ht he hw h.2 hv hve)⟩⟩

/-- Batches of new edges from different parent sites do not overlap. -/
theorem parents :
    Set.PairwiseDisjoint (↑(front H r t)) (outward H r t) := by
  intro v hv w hw hn
  refine Finset.disjoint_left.mpr fun e he he' => ?_
  exact hn (T.edge ht (branch_mem hv he) (Finset.mem_sdiff.mp hv).1
    ((mem_starAt H).mp (Finset.mem_sdiff.mp he).1) (Finset.mem_sdiff.mp hw).1
    ((mem_starAt H).mp (Finset.mem_sdiff.mp he').1))

/-- The parent edge is the sole occupied slot at a newly reached site. -/
theorem slots (hd : regular H D) {v : V} (hv : v ∈ front H r t) :
    (outward H r t v).card = D := by
  obtain ⟨e,he,hve⟩ := (mem_vertices H r).mp (Finset.mem_sdiff.mp hv).1
  have h : outward H r t v = (starAt H v).erase e := by
    ext f
    rw [outward,Finset.mem_sdiff,Finset.mem_erase,mem_starAt]
    exact ⟨fun h' => ⟨fun heq => h'.2 (heq ▸ he),h'.1⟩,
      fun h' => ⟨h'.2,fun hf => h'.1 (T.site ht.le hv hf h'.2 he hve)⟩⟩
  rw [h,Finset.card_erase_of_mem ((mem_starAt H).mpr hve),hd v,Nat.add_sub_cancel]

/-- A child of one newly reached edge cannot lie on another such edge. -/
theorem unique {e f : E} (he : e ∈ branches H r t) (hf : f ∈ branches H r t)
    {v : V} (hv : v ∈ children H r t e) (hvf : v ∈ H f) : e = f := by
  have h : v ∈ front H r (t+1) := by
    rw [children_union]
    exact Finset.mem_biUnion.mpr ⟨e,he,hv⟩
  exact T.site ht h (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp hv).1
    (Finset.mem_sdiff.mp hf).1 hvf

/-- Thus all newly exposed site blocks are disjoint. -/
theorem blocks :
    Set.PairwiseDisjoint (↑(branches H r t)) (children H r t) := by
  intro e he f hf hn
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  exact hn (T.unique ht he hf hv (Finset.mem_sdiff.mp hv').1)

end TreeAt

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
