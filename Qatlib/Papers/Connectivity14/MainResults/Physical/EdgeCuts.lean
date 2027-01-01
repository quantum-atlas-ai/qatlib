/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Cuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transfer of vertex lower bounds to edge cuts

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

variable {c : ι → Bool} {v u : ι}

/-- A graph on at least 2k vertices which survives fewer than k vertex
deletions cannot have a smaller edge cut. The endpoint sets of a smaller
cut would each have to exhaust their entire side. -/
theorem edge_lower (hn : 2*k ≤ Fintype.card ι)
    (hs : ∀ u v, A u v ≠ 0 → A v u ≠ 0) (hr : survives A k)
    (hc : splitOff ∅ c) : k ≤ (crossing A c).card := by
  obtain ⟨u,v,_,_,hu,hv⟩ := hc
  by_contra! lt
  have hc : ∀ p, (ends A c p).card < k :=
    fun _ => lt_of_le_of_lt Finset.card_image_le lt
  have h₀ : v ∉ ends A c false := by
    intro h
    have := ends_color h
    simp [hv] at this
  have h₁ : u ∉ ends A c true := by
    intro h
    have := ends_color h
    simp [hu] at this
  have cov : Finset.univ ⊆ ends A c false ∪ ends A c true := by
    intro x _
    rw [Finset.mem_union]
    cases hx : c x
    · left
      by_contra h
      exact hr _ (hc false) c (ends_flat hs c false) ⟨x,v,h,h₀,hx,hv⟩
    · right
      by_contra h
      exact hr _ (hc true) c (ends_flat hs c true) ⟨u,x,h₁,h,hu,hx⟩
  have hb := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ] at hb
  linarith [hc true,hc false]

/-- An explicit small cut completes the minimum edge-cut certificate. -/
theorem edge_cut (hn : 2*k ≤ Fintype.card ι)
    (hs : ∀ u v, A u v ≠ 0 → A v u ≠ 0) (hr : survives A k)
    (hc : splitOff ∅ c) (hd : (crossing A c).card = k) : edgeConnectivity A k := by
  refine ⟨⟨c,hc,hd⟩,?_⟩
  rintro n ⟨b,hb,rfl⟩
  exact edge_lower hn hs hr hb

/-- The open neighborhood of a vertex, read directly from the physical
adjacency matrix. -/
def neighbors (A : Matrix ι ι ℂ) (u : ι) := Finset.univ.filter fun v => A u v ≠ 0

/-- The cut isolating the distinguished vertex. -/
def apart (u : ι) (v : ι) := decide (v ≠ u)

omit [DecidableEq ι] in
/-- Membership is equivalent to a nonzero matrix entry. -/
theorem neighbor : v ∈ neighbors A u ↔ A u v ≠ 0 := by simp [neighbors]

/-- Deleting the neighbors of a vertex with a nonneighbor gives a
vertex cut. -/
theorem isolate (hs : ∀ u v, A u v ≠ 0 → A v u ≠ 0) (h₀ : A u u = 0)
    (hv : v ≠ u) (he : A u v = 0) :
    flatOff A (neighbors A u) (apart u) ∧ splitOff (neighbors A u) (apart u) := by
  constructor
  · intro x y hx hy hxy
    have hxu : x ≠ u := by
      rintro rfl
      exact hy (neighbor.mpr hxy)
    have hyu : y ≠ u := by
      rintro rfl
      exact hx (neighbor.mpr (hs x y hxy))
    simp [apart,hxu,hyu]
  · exact ⟨u,v,mt neighbor.mp (not_not.mpr h₀),mt neighbor.mp (not_not.mpr he),
      by simp [apart],by simp [apart,hv]⟩

/-- The number of crossing edges in the singleton cut is the degree. -/
theorem degree_cut (h₀ : A u u = 0) :
    (crossing A (apart u)).card = (neighbors A u).card := by
  have he : crossing A (apart u) = (neighbors A u).image (fun v => (u,v)) := by
    ext ⟨x,y⟩
    rw [crosses,Finset.mem_image]
    constructor
    · rintro ⟨hx,_,ha⟩
      have : x = u := by simpa [apart] using hx
      subst x
      exact ⟨y,neighbor.mpr ha,rfl⟩
    · rintro ⟨v,hv,h⟩
      cases h
      have hne := neighbor.mp hv
      have hvu : y ≠ u := by rintro rfl; exact hne h₀
      exact ⟨by simp [apart],by simp [apart,hvu],hne⟩
  rw [he,Finset.card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)]

/-- Matching degree and deletion bounds certify both connectivities. -/
theorem tight (hn : 2*k ≤ Fintype.card ι)
    (hs : ∀ u v, A u v ≠ 0 → A v u ≠ 0) (hr : survives A k)
    (h₀ : A u u = 0) (hv : v ≠ u) (he : A u v = 0)
    (hk : (neighbors A u).card = k) :
    vertexConnectivity A k ∧ edgeConnectivity A k := by
  obtain ⟨hf,hc⟩ := isolate hs h₀ hv he
  refine ⟨vertex_cut hr hk hf hc,edge_cut hn hs hr ?_ ((degree_cut h₀).trans hk)⟩
  exact ⟨u,v,by simp,by simp,by simp [apart],by simp [apart,hv]⟩

end Qatlib.Papers.Connectivity14.MainResults.Physical
