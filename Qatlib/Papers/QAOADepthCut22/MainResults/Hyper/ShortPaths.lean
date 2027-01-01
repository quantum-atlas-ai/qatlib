/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Incidence

@[expose] public section

/-!
# A unique parent in each retained incidence layer

Two distinct parents would give different simple paths of length
at most 2p+1 in the incidence graph. These would exhibit a Berge
cycle of length at most 2p+1, contrary to Theorem 2.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Sum SimpleGraph

variable {V E : Type} {H : E → Finset V} {k p t : ℕ} {v : V} {e : E}

/-- Two short incidence walks avoiding the new starting node must
enter through the same neighbor. -/
theorem unique_neighbor [DecidableEq V] [DecidableEq E] (hg : largeGirth H p)
    {x y z r : V ⊕ E} (hy : (incidence H).Adj x y) (hz : (incidence H).Adj x z)
    {a : (incidence H).Walk y r} {b : (incidence H).Walk z r}
    (ha : x ∉ a.support) (hb : x ∉ b.support)
    (la : a.length ≤ 2*p) (lb : b.length ≤ 2*p) : y = z := by
  have hy' : (Walk.cons hy a.bypass).IsPath :=
    a.bypass_isPath.cons fun h => ha (a.support_bypass_subset_support h)
  have hz' : (Walk.cons hz b.bypass).IsPath :=
    b.bypass_isPath.cons fun h => hb (b.support_bypass_subset_support h)
  by_contra hn
  have hne : Walk.cons hy a.bypass ≠ Walk.cons hz b.bypass := by
    intro h
    apply hn
    simpa using congrArg (fun w => w.getVert 1) h
  obtain ⟨w,_,_,c,hc,hsize⟩ := hy'.exists_isCycle_length_le_add_of_ne hz' hne
  have hcw := hg w c hc
  have ha' := a.length_bypass_le_length
  have hb' := b.length_bypass_le_length
  simp only [Walk.length_cons] at hsize
  omega

variable [DecidableEq V] [Fintype E] [DecidableEq E] (hu : uniform H k) {r : E}
include hu

/-- A route to the root from a retained edge needs only earlier
sites. It never visits newly exposed ones. -/
theorem edge_route (he : e ∈ edges H r t) :
    ∃ w : (incidence H).Walk (.inr e) (.inr r), w.length ≤ 2*t ∧
      (∀ u, inl u ∈ w.support → u ∈ earlier H r t) ∧
      (∀ a, inr a ∈ w.support → a ∈ edges H r t) := by
  induction t generalizing e with
  | zero =>
    simp only [edges,Finset.mem_singleton] at he
    subst e
    exact ⟨Walk.nil,by simp [edges]⟩
  | succ t ih =>
    obtain ⟨u,hu',hue⟩ := (mem_next H r).mp he
    obtain ⟨a,ha,hua⟩ := (mem_vertices H r).mp hu'
    obtain ⟨w,hw,hv,hf⟩ := ih ha
    have hy : (incidence H).Adj (inr e) (inl u) := hue
    have hz : (incidence H).Adj (inl u) (inr a) := hua
    refine ⟨Walk.cons hy (Walk.cons hz w),by simp only [Walk.length_cons];omega,?_,?_⟩
    · intro x hx
      simp only [Walk.support_cons,List.mem_cons,Sum.inl.injEq,reduceCtorEq,false_or] at hx
      rw [earlier]
      rcases hx with rfl|hx
      · exact hu'
      exact earlier_subset H r t (hv x hx)
    · intro b hb
      simp only [Walk.support_cons,List.mem_cons,Sum.inr.injEq,reduceCtorEq,false_or] at hb
      rcases hb with rfl|hb
      · exact he
      exact edges_mono H r hu t (hf b hb)

/-- A route from an exposed site uses only retained edges. -/
theorem site_route (hv : v ∈ vertices H r t) :
    ∃ w : (incidence H).Walk (.inl v) (.inr r), w.length ≤ 2*t+1 ∧
      ∀ a, inr a ∈ w.support → a ∈ edges H r t := by
  obtain ⟨a,ha,hva⟩ := (mem_vertices H r).mp hv
  obtain ⟨w,hw,_,hf⟩ := edge_route hu ha
  have hy : (incidence H).Adj (inl v) (inr a) := hva
  refine ⟨Walk.cons hy w,by simp only [Walk.length_cons];omega,?_⟩
  simpa only [Walk.support_cons,List.mem_cons,reduceCtorEq,false_or] using hf

/-- A newly reached site lies on only one retained edge. -/
theorem unique_edge (hg : largeGirth H p) (ht : t ≤ p)
    (hv : v ∈ front H r t) {a b : E}
    (ha : a ∈ edges H r t) (hva : v ∈ H a) (hb : b ∈ edges H r t) (hvb : v ∈ H b) :
    a = b := by
  have hn := (Finset.mem_sdiff.mp hv).2
  obtain ⟨u,lu,hu',_⟩ := edge_route hu ha
  obtain ⟨w,lw,hw',_⟩ := edge_route hu hb
  apply Sum.inr.inj
  exact unique_neighbor hg (x := inl v) (a := u) (b := w) hva hvb
    (fun h => hn (hu' v h)) (fun h => hn (hw' v h)) (by omega) (by omega)

/-- A newly reached edge contains only one previous site. -/
theorem unique_site (hg : largeGirth H p) (ht : t < p)
    (he : e ∈ branches H r t) {a b : V}
    (ha : a ∈ vertices H r t) (hae : a ∈ H e) (hb : b ∈ vertices H r t) (hbe : b ∈ H e) :
    a = b := by
  have hn := (Finset.mem_sdiff.mp he).2
  obtain ⟨u,lu,hu'⟩ := site_route hu ha
  obtain ⟨w,lw,hw'⟩ := site_route hu hb
  apply Sum.inl.inj
  exact unique_neighbor hg (x := inr e) (a := u) (b := w) hae hbe
    (fun h => hn (hu' e h)) (fun h => hn (hw' e h)) (by omega) (by omega)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
