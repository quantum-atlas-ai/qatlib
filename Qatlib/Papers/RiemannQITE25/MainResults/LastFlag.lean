/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.ContactSplit

@[expose] public section

/-!
# Cost of the fresh last flag with stored conjunctions

For the binary-control implementation on pp. 5–6 of
arXiv:2504.01065v1, the final writer may use any pair of wires,
including previous results, copies of input bits and fixed work
bits. A wire initially containing the full control result, a general
encoded function or entanglement between work bits is outside this
input model. The writer uses unitary gates before the phase.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.LastFlag

open Matrix WireSeparation FlagLayers FlagLimit PhysicalContact FlagAddress

variable {W : Type} [DecidableEq W]

private theorem inside {S : Finset W} {g : Gate W} (h : endpoints g ⊆ S) :
    g.first ∈ S ↔ g.second ∈ S :=
  iff_of_true (h (by simp [endpoints])) (h (by simp [endpoints]))

private theorem apart {S : Finset W} {g : Gate W} (h : Disjoint S (endpoints g)) :
    g.first ∈ S ↔ g.second ∈ S :=
  iff_of_false (fun ha => Finset.disjoint_left.mp h ha (by simp [endpoints]))
    (fun hb => Finset.disjoint_left.mp h hb (by simp [endpoints]))

/-- Either a cut isolates the target together with at most one other
wire, or a single triple containing the target covers both contacts. -/
theorem components (t : W) (g h : Gate W) :
    (∃ S : Finset W, t ∈ S ∧ S.card ≤ 2 ∧
        (g.first ∈ S ↔ g.second ∈ S) ∧ (h.first ∈ S ↔ h.second ∈ S)) ∨
    (∃ a b, a ≠ b ∧ a ≠ t ∧ b ≠ t ∧
      endpoints g ⊆ {a,b,t} ∧ endpoints h ⊆ {a,b,t}) := by
  let S := endpoints g ∪ endpoints h
  have hg : endpoints g ⊆ S := Finset.subset_union_left
  have hh : endpoints h ⊆ S := Finset.subset_union_right
  have hg' : (endpoints g).card ≤ 2 := Finset.card_le_two
  have hh' : (endpoints h).card ≤ 2 := Finset.card_le_two
  by_cases ht : t ∈ S
  · by_cases hd : Disjoint (endpoints g) (endpoints h)
    · left
      rcases Finset.mem_union.mp ht with u|u
      · exact ⟨_,u,hg',inside (Finset.Subset.refl _),apart hd⟩
      · exact ⟨_,u,hh',apart hd.symm,inside (Finset.Subset.refl _)⟩
    by_cases h₂ : S.card ≤ 2
    · exact Or.inl ⟨S,ht,h₂,inside hg,inside hh⟩
    right
    have he : S.card ≠ (endpoints g).card + (endpoints h).card :=
      fun e => hd (Finset.card_union_eq_card_add_card.mp e)
    have hc : S.card ≤ (endpoints g).card + (endpoints h).card := Finset.card_union_le _ _
    have hu : (S.erase t).card = 2 := by
      have := Finset.card_erase_add_one ht
      omega
    obtain ⟨a,b,h₁,hab⟩ := Finset.card_eq_two.mp hu
    have hat : a ≠ t := (Finset.mem_erase.mp (show a ∈ S.erase t by rw [hab]; simp)).1
    have hbt : b ≠ t := (Finset.mem_erase.mp (show b ∈ S.erase t by rw [hab]; simp)).1
    have hsub : S ⊆ {a,b,t} := by
      intro i hi
      by_cases he' : i = t
      · simp [he']
      have hmem := Finset.mem_erase.mpr ⟨he',hi⟩
      rw [hab] at hmem
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem ⊢
      tauto
    exact ⟨a,b,h₁,hat,hbt,hg.trans hsub,hh.trans hsub⟩
  · have hd : Disjoint ({t} : Finset W) S := Finset.disjoint_singleton_left.mpr ht
    exact Or.inl ⟨{t},by simp,by simp,apart (hd.mono_right hg),apart (hd.mono_right hh)⟩

variable [Fintype W] {I : Type} [Fintype I] [DecidableEq I] {x : Finset I → Bits W} {t : W}

/-- Arbitrary choices of both pairs fail even the weak detection test.
No single wire other than the target is required to be returned intact. -/
theorem two_contacts (hl : Labels x) (hz : ∀ a, x a t = false)
    {g h : Gate W} (hg : Legal g) (hh : Legal h) :
    ¬ Recognizes x t (action h * action g) := by
  rcases components t g h with ⟨S,ht,hS,ha,hb⟩|⟨a,b,hab,hat,hbt,ha,hb⟩
  · exact small ht hS (WireSeparation.mul (separated h hb) (separated g ha)) hl hz
  · obtain ⟨P,Q,D,he⟩ := ContactSplit.product hab hat hbt hg hh ha hb
    exact fun hr => cannot_detect P Q (ContactSplit.restrict_detection hab hat hbt hl hz hr he)

/-- Normal form with one pair per charged layer. Local gates on a pair
are included in its arbitrary unitary, and all spectators have independent
one-wire gates. A purely local circuit has no charged layer. -/
inductive Writer (W : Type) where
  | localOnly (A : W → Single)
  | sequence (first : Gate W) (later : List (Gate W))

/-- Number of paid two-wire interactions. -/
def count : Writer W → ℕ
  | .localOnly _ => 0
  | .sequence _ gs => gs.length + 1

/-- Each paid pair must have two distinct physical endpoints. -/
def allowed : Writer W → Prop
  | .localOnly _ => True
  | .sequence g gs => ∀ m ∈ g :: gs, Legal m

/-- Execute the layers in chronological order on the full register. -/
def execute : Writer W → Map W
  | .localOnly A => factors Finset.univ fun i => (A i).val
  | .sequence g gs => gs.foldl (fun M m => action m * M) (action g)

/-- A fresh target recording the full condition needs at least three
two-wire gates, even with the stored labels supplied for free. -/
theorem three_le (hl : Labels x) (hz : ∀ a, x a t = false)
    (w : Writer W) (hw : allowed w) (hr : Recognizes x t (execute w)) :
    3 ≤ count w := by
  cases w with
  | localOnly A =>
    exact (small (T := {t}) (by simp) (by simp)
      (factors_separate _ _ _) hl hz hr).elim
  | sequence g gs =>
    cases gs with
    | nil =>
      by_cases h : t ∈ endpoints g
      · exact (small h Finset.card_le_two
          (separated g (inside (Finset.Subset.refl _))) hl hz hr).elim
      · have hd := Finset.disjoint_singleton_left.mpr h
        exact (small (T := {t}) (by simp) (by simp) (separated g (apart hd)) hl hz hr).elim
    | cons k ks =>
      cases ks with
      | nil =>
        change ∀ m ∈ [g,k], Legal m at hw
        exact (two_contacts hl hz (hw g (by simp)) (hw k (by simp)) hr).elim
      | cons l ls => simp [count]

end Qatlib.Papers.RiemannQITE25.MainResults.LastFlag
