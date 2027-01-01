/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinCross
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reconstructing coordinate lines from large cliques

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A : Type} {L : Board A} {i j k : Fin 3} {a b : A}

variable [Fintype A]

/-- A pairwise intersecting family of more than six cells is contained
in a coordinate line. Otherwise we could encode the cells by darts. -/
theorem clique (hn : 6 < Fintype.card A)
    (c : A → Cell L) (hc : Function.Injective c)
    (hs : ∀ a b, ∃ i, (c a).val i = (c b).val i) :
    ∃ i b, ∀ a, (c a).val i = b := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
  by_contra hn'
  have other (i : Fin 3) : ∃ b, (c b).val i ≠ (c a).val i := by
    by_contra! hall
    exact hn' ⟨i,_,hall⟩
  choose z hz using other
  have cover (b : A) : ∃ p : Dart, (c b).val p.val.1 = (c a).val p.val.1 ∧
      (c b).val p.val.2 = (c (z p.val.1)).val p.val.2 := by
    obtain ⟨i,hi⟩ := hs b a
    obtain ⟨j,hj⟩ := hs b (z i)
    have h : i ≠ j := by
      rintro rfl
      exact hz i (hj.symm.trans hi)
    exact ⟨⟨(i,j),h⟩,hi,hj⟩
  choose p hp using cover
  have hinj : Function.Injective p := by
    intro b d e
    have hb := hp b
    rw [e] at hb
    exact hc (determine (p d).property (hb.1.trans (hp d).1.symm)
      (hb.2.trans (hp d).2.symm))
  exact hn.not_ge ((Fintype.card_le_of_injective p hinj).trans_eq six)

/-- The two-sided line correspondence of a graph automorphism. -/
def maps (f : graph L ≃g graph L) (i : Fin 3) (a : A) (j : Fin 3) (b : A) :=
  ∀ x : Cell L, (f x).val j = b ↔ x.val i = a

/-- Every line is taken onto a line, with surjectivity from equal sizes. -/
theorem line_image (hn : 6 < Fintype.card A)
    (f : graph L ≃g graph L) (i : Fin 3) (a : A) :
    ∃ j b, maps f i a j b := by
  classical
  obtain ⟨k,hk⟩ := exists_ne i
  let t := (onLine L hk.symm a).symm
  let c : A → Cell L := fun z => f (t z).val
  have hc : Function.Injective c :=
    fun _ _ e => t.injective (Subtype.ext (f.injective e))
  have hs (u v : A) : ∃ j, (c u).val j = (c v).val j := by
    by_cases h : (t u).val = (t v).val
    · exact ⟨i,by simp [c,h]⟩
    exact (f.map_adj_iff.mpr ⟨h,i,(t u).property.trans (t v).property.symm⟩).2
  obtain ⟨j,b,hb⟩ := clique hn c hc hs
  let g : A → Line L j b := fun u => ⟨c u,hb u⟩
  have hg : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2
    ⟨fun _ _ h => hc (congrArg Subtype.val h),(length L j b).symm⟩
  refine ⟨j,b,fun x => ⟨fun e => ?_,fun e => ?_⟩⟩
  · obtain ⟨u,hu⟩ := hg.2 ⟨f x,e⟩
    have ht : (t u).val = x := f.injective (congrArg Subtype.val hu)
    exact ht ▸ (t u).property
  · obtain ⟨u,hu⟩ := t.surjective ⟨x,e⟩
    simpa [c,hu] using hb u

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
