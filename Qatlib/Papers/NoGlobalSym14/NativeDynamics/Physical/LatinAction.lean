/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinClique
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coordinate action of a graph automorphism

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A : Type} {L : Board A} {i j k : Fin 3} {a b : A}

variable {f : graph L ≃g graph L}

/-- Any label occurs on a nonempty line, irrespective of direction. -/
theorem attained (L : Board A) (i : Fin 3) (a : A) : ∃ x : Cell L, x.val i = a := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨meetAt L hj.symm a a,left L hj.symm a a⟩

/-- Different lines in a parallel class are sent to parallel lines. -/
theorem parallel {c d : A} (u : maps f i a j b) (v : maps f i c k d) (h : a ≠ c) :
    j = k := by
  by_contra he
  obtain ⟨x,hx⟩ := f.surjective (meetAt L he b d)
  have ha : x.val i = a := (u x).mp (by rw [hx,left])
  have hc : x.val i = c := (v x).mp (by rw [hx,right])
  exact h (ha.symm.trans hc)

/-- Every graph automorphism has a coordinate permutation and a
permutation of the labels in each direction. -/
def Acts (f : graph L ≃g graph L) (σ : Equiv.Perm (Fin 3))
    (π : Fin 3 → Equiv.Perm A) :=
  ∀ x : Cell L, ∀ i, (f x).val (σ i) = π i (x.val i)

/-- A line map makes the labels in each class injective. -/
theorem class_injective (σ : Fin 3 → Fin 3) (π : Fin 3 → A → A)
    (hm : ∀ i a, maps f i a (σ i) (π i a)) (i : Fin 3) : Function.Injective (π i) := by
  intro a b e
  obtain ⟨x,hx⟩ := attained L i a
  exact hx.symm.trans ((hm i b x).mp (((hm i a x).mpr hx).trans e))

/-- Different directions must stay different. -/
theorem axes_injective {a b : A} (hab : a ≠ b)
    (σ : Fin 3 → Fin 3) (π : Fin 3 → A → A)
    (hm : ∀ i a, maps f i a (σ i) (π i a)) : Function.Injective σ := by
  intro i j e
  by_contra h
  have key (c : A) : π i c = π j a :=
    (((hm i c _).mpr (left L h c a)).symm.trans
      (by rw [e]; exact (hm j a _).mpr (right L h c a)))
  exact hab (class_injective σ π hm i ((key a).trans (key b).symm))

/-- Recover the full coordinate action without assuming that the
graph automorphism respects a particular ordering of the directions. -/
theorem acts [Fintype A] (hn : 6 < Fintype.card A) (f : graph L ≃g graph L) :
    ∃ σ π, Acts f σ π := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne A
  choose s π hs using line_image hn f
  let σ : Fin 3 → Fin 3 := fun i => s i a
  have hm (i : Fin 3) (c : A) : maps f i c (σ i) (π i c) := by
    have he : σ i = s i c := by
      by_cases h : a = c
      · rw [← h]
      · exact parallel (hs i a) (hs i c) h
    rw [he]
    exact hs i c
  refine ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr
    ⟨axes_injective hab σ π hm,rfl⟩), fun i => Equiv.ofBijective (π i)
    ((Fintype.bijective_iff_injective_and_card (π i)).mpr
      ⟨class_injective σ π hm i,rfl⟩),?_⟩
  exact fun x i => (hm i (x.val i) x).mpr rfl

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
