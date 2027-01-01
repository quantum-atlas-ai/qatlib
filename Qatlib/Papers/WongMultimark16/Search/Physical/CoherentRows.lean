/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PairA
public import Qatlib.Papers.WongMultimark16.Search.Physical.EqualPair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common marked direction for the full range of Table 1

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- The destinations of a set of marked arcs. -/
def heads (F : Finset (Vertex m)) := F.image (fun v => v.2.val)

/-- A one-row arrangement has distinct marked destinations and is
exactly the corresponding same-clique assignment. -/
theorem Layout.identify (h : Layout {i} F k) :
    i ∉ heads F ∧ (heads F).card = k ∧ F = SameClique.marks i (heads F) := by
  have hr : ∀ v ∈ F, v.1 = i := by
    intro v hv
    exact Finset.mem_singleton.mp (in_rows.mp (h.subset hv))
  constructor
  · intro he
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp he
    exact v.2.property (e.trans (hr v hv).symm)
  constructor
  · have ht : Set.InjOn (fun v : Vertex m => v.2.val) F := by
      intro x hx y hy he
      exact same.mpr ⟨(hr x hx).trans (hr y hy).symm,he⟩
    rw [heads,Finset.card_image_of_injOn ht,h.count,Finset.card_singleton,one_mul]
  ext1 v
  rw [SameClique.marks,Finset.mem_filter,heads,Finset.mem_image]
  constructor
  · exact fun hv => ⟨Finset.mem_univ _,hr v hv,v,hv,rfl⟩
  rintro ⟨_,he,w,hw,ht⟩
  exact (show w = v from same.mpr ⟨(hr w hw).trans he.symm,ht⟩) ▸ hw

/-- The eight-color proof covers all fixed k≥2 one-row placements. -/
theorem Layout.one_row (h : Layout R F k) (hp : R.card = 1) (hk : 2 ≤ k) (hm : k+2 ≤ m) :
    OneMarkedDirection F := by
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hp
  obtain ⟨hi,hc,he⟩ := h.identify
  rw [he,← SameClique.positions hi k]
  exact (SameClique.realize hi hc hk hm).one_direction (c := 0) rfl

/-- Either there are just two marks, or all the marks share one row. -/
def tableCounts (p k : ℕ) := p*k = 2 ∨ (p = 1 ∧ 2 ≤ k)

/-- The coherent accepting direction is derived in both cases. -/
theorem Layout.coherent (h : Layout R F k) (hc : tableCounts R.card k) (hm : k+2 ≤ m) :
    OneMarkedDirection F := by
  rcases hc with ht|⟨hp,hk⟩
  · exact two_by_count (h.count.trans ht)
  exact h.one_row hp hk hm

end Qatlib.Papers.WongMultimark16.Search.Physical
