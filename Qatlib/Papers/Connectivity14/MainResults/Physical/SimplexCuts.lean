/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexRows
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lower bound on the cost of disconnecting simplex cliques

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

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

variable {D : Finset (Vertex m)} {c : Vertex m → Bool} {g : Label m → Bool}

/-- All survivors in one clique have the same color. Assign an arbitrary
color to a clique with no survivors. -/
theorem clique_colors (hf : flatOff (adjacency m) D c) :
    ∃ g : Label m → Bool, ∀ u ∉ D, g u.1 = c u := by
  classical
  let g := fun p => decide (∃ v : Vertex m, v.1 = p ∧ v ∉ D ∧ c v = true)
  refine ⟨g,fun u hu => ?_⟩
  cases hc : c u
  · apply decide_eq_false
    rintro ⟨v,hv,hD,ht⟩
    have hn : u ≠ v := fun e => by rw [e,ht] at hc; contradiction
    have he := hf u v hu hD (edge.mpr (.inl ⟨hv.symm,hn⟩))
    simp [hc,ht] at he
  · exact decide_eq_true ⟨u,rfl,hu,hc⟩

/-- Every pair of cliques on different sides forces deletion of at least
one of the two endpoints of their unique inter-clique edge. -/
theorem broken (hf : flatOff (adjacency m) D c) (hg : ∀ u ∉ D, g u.1 = c u)
    (hi : g i = false) (hj : g j ≠ false) :
    ∃ v : D, (v.val.1 = i ∧ v.val.2.val = j) ∨ (v.val.1 = j ∧ v.val.2.val = i) := by
  have h : j ≠ i := fun e => hj (e ▸ hi)
  by_cases hd : node h ∈ D
  · exact ⟨⟨node h,hd⟩,.inl ⟨rfl,rfl⟩⟩
  by_cases hd' : node h.symm ∈ D
  · exact ⟨⟨node h.symm,hd'⟩,.inr ⟨rfl,rfl⟩⟩
  have eq : g i = g j :=
    (hg _ hd).trans ((hf _ _ hd hd' (across h)).trans (hg _ hd').symm)
  exact (hj (eq.symm.trans hi)).elim

/-- Distinct pairs with a fixed orientation need distinct deletions. -/
theorem pairs_le (hf : flatOff (adjacency m) D c) (hg : ∀ u ∉ D, g u.1 = c u) :
    Fintype.card {i // g i = false} * Fintype.card {j // ¬ g j = false} ≤ D.card := by
  let P := {i // g i = false} × {j // ¬ g j = false}
  have he := fun w : P => broken hf hg w.1.property w.2.property
  choose f h using he
  have hinj : Function.Injective f := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩ ⟨⟨l,hl⟩,⟨q,hq⟩⟩ he
    have h₁ := h (⟨i,hi⟩,⟨j,hj⟩)
    have h₂ := h (⟨l,hl⟩,⟨q,hq⟩)
    rw [he] at h₁
    simp only at h₁ h₂
    apply Prod.ext
    · apply Subtype.ext
      change i = l
      grind
    · apply Subtype.ext
      change j = q
      grind
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [P,Fintype.card_prod,Fintype.card_coe] using hc

/-- Every nontrivial partition of M+1 labels has at least M crossing
pairs. -/
theorem pairs_ge (hi : g i = false) (hj : g j = true) :
    m ≤ Fintype.card {i // g i = false} * Fintype.card {j // ¬ g j = false} := by
  have h₀ : 1 ≤ Fintype.card {i // g i = false} :=
    Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
  have h₁ : 1 ≤ Fintype.card {j // ¬ g j = false} :=
    Fintype.card_pos_iff.mpr ⟨⟨j,by simp [hj]⟩⟩
  have hs : Fintype.card {i // g i = false} + Fintype.card {j // ¬ g j = false} = m+1 := by
    simp only [Fintype.card_subtype]
    rw [Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin]
  nlinarith

/-- Deleting fewer than M vertices never disconnects the simplex. -/
theorem robust (m : ℕ) : survives (adjacency m) m := by
  rintro D hD c hf ⟨u,v,hu,hv,h₀,h₁⟩
  obtain ⟨g,hg⟩ := clique_colors hf
  have hl := pairs_ge ((hg u hu).trans h₀) ((hg v hv).trans h₁)
  exact hD.not_ge (hl.trans (pairs_le hf hg))

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
