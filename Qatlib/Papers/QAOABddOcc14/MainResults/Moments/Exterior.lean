/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Characters
public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Degree

@[expose] public section

/-!
# Exterior variables for the three marked sites of (20)–(32)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Moments

open scoped BigOperators

open Incidence Readout

variable {n l D : ℕ} {T : Finset (Triple n)} {p q : Triple n} {A : E3Instance n}

/-- Variables of q outside the marked triple p. -/
def outside (p q : Triple n) := q.sites \ p.sites

/-- At most three terms have the same exterior pair. The central clause
alone has empty support. -/
def multiplicity (p q : Triple n) := if q = p then 1 else 3

/-- Every surviving noncentral clause has an exterior pair. -/
theorem outside_card (h : q ∈ near T p) : (outside p q).card = 2 := by
  have he := Finset.card_sdiff_add_card_inter q.sites p.sites
  rw [q.sites_card,((mem_near T p q).mp h).2] at he
  unfold outside
  omega

/-- The only term with no exterior sites is the center. -/
theorem central (h : q ∈ group T p) (he : outside p q = ∅) : q = p := by
  rcases Finset.mem_insert.mp h with h|h
  · exact h
  · have hn := outside_card h
    rw [he,Finset.card_empty] at hn
    contradiction

/-- Each noncentral site set is obtained by inserting one marked bit. -/
theorem recover (h : q ∈ near T p) :
    ∃ i ∈ p.sites, insert i (outside p q) = q.sites := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ((mem_near T p q).mp h).2
  have hm : i ∈ q.sites ∩ p.sites := by simp [hi]
  refine ⟨i,(Finset.mem_inter.mp hm).2,?_⟩
  have he := Finset.sdiff_union_inter q.sites p.sites
  rw [hi,Finset.union_singleton] at he
  exact he

/-- The pointwise multiplicity cap is valid without any linearity
restriction on the underlying triple system. -/
theorem outside_capped (T : Finset (Triple n)) (p : Triple n) :
    capped (group T p) (outside p) (multiplicity p) := by
  intro q hq
  unfold multiplicity
  split
  next h =>
    subst q
    refine (Finset.card_le_card (t := {p}) ?_).trans_eq (Finset.card_singleton _)
    intro a ha
    obtain ⟨hg,he⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_singleton.mpr (central hg (by simpa [outside] using he))
  next h =>
    let S := (group T p).filter fun k => outside p k = outside p q
    have hs : S.image Triple.sites ⊆ p.sites.image (fun i => insert i (outside p q)) := by
      intro b hb
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hg,he⟩ := Finset.mem_filter.mp hk
      have hn : k ≠ p := by
        intro e
        exact h (central hq (by simpa [e,outside] using he.symm))
      obtain ⟨i,hi,hh⟩ := recover ((Finset.mem_insert.mp hg).resolve_left hn)
      exact Finset.mem_image.mpr ⟨i,hi,by rw [← he];exact hh⟩
    rw [← Finset.card_image_of_injective S Triple.sites_injective]
    exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq p.sites_card)

end Qatlib.Papers.QAOABddOcc14.MainResults.Moments
