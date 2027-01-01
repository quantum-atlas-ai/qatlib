/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Grid

@[expose] public section

/-!
# The grid satisfies the one-variable overlap condition

The common site of a pair is a center or a specific fiber. A center
and a column uniquely label a clause. Two masked addresses on distinct
axes determine the original center.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.GridExample

open Dependence
variable {h s d m : ℕ} (e : Fin m ≃ Center h s × Fin d)

/-- Two different axes of agreement and a common column force label equality. -/
theorem equal {i j : Fin m} (hc : (e i).2 = (e j).2) {t u : Fin h} (hne : t ≠ u)
    (ht : mask (e i).1 t = mask (e j).1 t)
    (hu : mask (e i).1 u = mask (e j).1 u) : i = j :=
  e.injective (Prod.ext (recover ht hu hne) hc)

/-- Scopes of distinct labels have at most a single common variable. -/
theorem overlap {i j : Fin m} (hne : i ≠ j) :
    (scope e i ∩ scope e j).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro (c|⟨l,t,w⟩) hx (c'|⟨l',u,w'⟩) hy
  · simp only [Finset.mem_inter,at_center] at hx hy
    exact congrArg Sum.inl (hx.1.trans hy.1.symm)
  · simp only [Finset.mem_inter,at_center] at hx
    simp only [Finset.mem_inter,at_aux] at hy
    exact (hne (e.injective (Prod.ext (hx.1.symm.trans hx.2)
      (hy.1.1.trans hy.2.1.symm)))).elim
  · simp only [Finset.mem_inter,at_aux] at hx
    simp only [Finset.mem_inter,at_center] at hy
    exact (hne (e.injective (Prod.ext (hy.1.symm.trans hy.2)
      (hx.1.1.trans hx.2.1.symm)))).elim
  · simp only [Finset.mem_inter,at_aux] at hx hy
    have htu : t = u := by
      by_contra htu
      exact hne (equal e (hx.1.1.trans hx.2.1.symm) htu
        (hx.1.2.trans hx.2.2.symm) (hy.1.2.trans hy.2.2.symm))
    subst u
    exact congrArg Sum.inr (Prod.ext (hx.1.1.symm.trans hy.1.1)
      (Prod.ext rfl (hx.1.2.symm.trans hy.1.2)))

/-- Distinctness as sets, needed independently of the chosen predicates. -/
theorem distinct (hh : 0 < h) : Function.Injective (scope e) := by
  intro i j he
  by_contra hn
  have hu := overlap e hn
  rw [he,Finset.inter_self,arity] at hu
  omega

/-- Two labels sharing a center have disjoint auxiliary sets. -/
theorem disjoint (c : Center h s) :
    ((atVertex (scope e) (Sum.inl c)) : Set (Fin m)).PairwiseDisjoint (bag e) := by
  intro i hi j hj hne
  change i ∈ atVertex (scope e) (Sum.inl c) at hi
  change j ∈ atVertex (scope e) (Sum.inl c) at hj
  simp only [atVertex,Finset.mem_filter] at hi hj
  have hi' : Sum.inl c ∈ scope e i := hi.2
  have hj' : Sum.inl c ∈ scope e j := hj.2
  refine Finset.disjoint_left.mpr fun v hvi hvj => ?_
  have h₁ : v ∈ scope e i := Finset.mem_insert_of_mem hvi
  have h₂ : v ∈ scope e j := Finset.mem_insert_of_mem hvj
  have he := Finset.card_le_one.mp (overlap e hne) v (Finset.mem_inter.mpr ⟨h₁,h₂⟩)
    _ (Finset.mem_inter.mpr ⟨hi',hj'⟩)
  exact separate e i c (he ▸ hvi)

/-- Either the centers agree, or the labels sharing an input have
the same column and agree on all but one center coordinate. -/
theorem classify {i j : Fin m} (hij : (scope e i ∩ scope e j).Nonempty) :
    (e i).1 = (e j).1 ∨
      (e i).2 = (e j).2 ∧ ∃ t : Fin h, mask (e i).1 t = mask (e j).1 t := by
  obtain ⟨v,hv⟩ := hij
  rcases v with c|⟨l,t,w⟩
  · simp only [Finset.mem_inter,at_center] at hv
    exact Or.inl (hv.1.symm.trans hv.2)
  · simp only [Finset.mem_inter,at_aux] at hv
    exact Or.inr ⟨hv.1.1.trans hv.2.1.symm,t,hv.1.2.trans hv.2.2.symm⟩

end Qatlib.Papers.QAOACSP16.MainResults.GridExample
