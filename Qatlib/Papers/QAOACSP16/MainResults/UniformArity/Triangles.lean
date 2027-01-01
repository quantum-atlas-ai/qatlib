/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Intersections

@[expose] public section

/-!
# Three pairwise intersections must be concurrent in the grid

There is no triangle with three distinct intersection sites. At high
degree many labels still meet at a common site, so this condition is
weaker than the literal exclusion of three pairwise intersections.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.GridExample

variable {h s d m : ℕ} (e : Fin m ≃ Center h s × Fin d) {i j k : Fin m}

private theorem meeting (hij : i ≠ j) (he : (e i).1 = (e j).1)
    (hik : (scope e i ∩ scope e k).Nonempty) (hjk : (scope e j ∩ scope e k).Nonempty) :
    (e i).1 = (e k).1 := by
  rcases classify e hik with h|hi
  · exact h
  rcases classify e hjk with h|hj
  · exact he.trans h
  exact (hij (e.injective (Prod.ext he (hi.1.trans hj.1.symm)))).elim

private theorem columns (hij : i ≠ j) (hjk : j ≠ k)
    (hi : (e i).2 = (e j).2) (hj : (e j).2 = (e k).2) (t u v : Fin h)
    (ht : mask (e i).1 t = mask (e j).1 t)
    (hu : mask (e j).1 u = mask (e k).1 u)
    (hv : mask (e i).1 v = mask (e k).1 v) : t = u := by
  by_contra hn
  by_cases hv' : t = v
  · subst v
    exact hjk (equal e hj hn (ht.symm.trans hv) hu)
  apply hij
  refine e.injective (Prod.ext ?_ hi)
  funext x
  by_cases hx : x = t
  · subst x
    exact (same hv hv').trans (same hu hn).symm
  exact same ht hx

/-- Concurrent intersections for every triple of distinct labels. -/
theorem concurrent (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x : (scope e i ∩ scope e j).Nonempty)
    (y : (scope e j ∩ scope e k).Nonempty)
    (z : (scope e i ∩ scope e k).Nonempty) :
    ∃ v, v ∈ scope e i ∧ v ∈ scope e j ∧ v ∈ scope e k := by
  have p (h₁ : (e i).1 = (e j).1) (h₂ : (e i).1 = (e k).1) :
      ∃ v, v ∈ scope e i ∧ v ∈ scope e j ∧ v ∈ scope e k :=
    ⟨Sum.inl (e i).1,(at_center _ _ _).mpr rfl,(at_center _ _ _).mpr h₁,
      (at_center _ _ _).mpr h₂⟩
  rcases classify e x with h₁|⟨hi,t,ht⟩
  · exact p h₁ (meeting e hij h₁ z y)
  rcases classify e y with h₂|⟨hj,u,hu⟩
  · have h₁ := meeting e hjk h₂ (by rw [Finset.inter_comm];exact x)
      (by rw [Finset.inter_comm];exact z)
    exact p h₁.symm (h₁.symm.trans h₂)
  rcases classify e z with h₃|⟨_,v,hv⟩
  · exact p (meeting e hik h₃ x (by rw [Finset.inter_comm];exact y)) h₃
  have he := columns e hij hjk hi hj t u v ht hu hv
  subst u
  exact ⟨Sum.inr ((e j).2,t,mask (e j).1 t),(at_aux _ _ _ _ _).mpr ⟨hi,ht⟩,
    (at_aux _ _ _ _ _).mpr ⟨rfl,rfl⟩,(at_aux _ _ _ _ _).mpr ⟨hj.symm,hu.symm⟩⟩

end Qatlib.Papers.QAOACSP16.MainResults.GridExample
