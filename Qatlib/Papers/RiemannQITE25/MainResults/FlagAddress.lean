/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.WireSeparation

@[expose] public section

/-!
# Address tests for a final conjunction flag

In the all-zero control of Fig. 1 in arXiv:2504.01065v1, an address
records the set of matched input positions. Each available wire encodes
a conjunction on a proper subset of the inputs, or a fixed bit. The
encoded wires may overlap or be repeated. The fresh target starts at zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagAddress

open WireSeparation FlagObstruction

variable {I W : Type} [Fintype I] [DecidableEq I]

/-- The ready input is the full set. A bit with a permanently false value
is also admitted. Free local basis changes can be included in the first layer. -/
def Labels (x : Finset I → Bits W) : Prop :=
  ∀ i, ∃ S : Finset I, S ≠ Finset.univ ∧
    ∀ a, x a i = if S ⊆ a then x Finset.univ i else false

/-- Detection allows arbitrary output trash and a nonzero hit probability
at the full address. Every input has a nonzero output. -/
def Recognizes (x : Finset I → Bits W) (t : W) (M : Map W) : Prop :=
  (∀ a, ∃ y, M y (x a) ≠ 0) ∧
  (∀ a y, M y (x a) ≠ 0 → y t = true → a = Finset.univ) ∧
  ∃ y, M y (x Finset.univ) ≠ 0 ∧ y t = true

variable {x : Finset I → Bits W} {M : Map W} {t : W}

omit [DecidableEq I] in
/-- Multiplication by an arbitrary nonzero amplitude on each input
column leaves the detection test unchanged. -/
theorem phases (d : Finset I → ℂ) (hd : ∀ a, d a ≠ 0) :
    Recognizes x t M ↔
    (∀ a, ∃ y, M y (x a) * d a ≠ 0) ∧
    (∀ a y, M y (x a) * d a ≠ 0 → y t = true → a = Finset.univ) ∧
    ∃ y, M y (x Finset.univ) * d Finset.univ ≠ 0 ∧ y t = true := by
  simp [Recognizes,hd]

variable [DecidableEq W]

omit [DecidableEq I] in
/-- Across an untouched cut, the side containing the fresh target must
already distinguish the all-match input from every other address. -/
theorem determines {T : Finset W} (ht : t ∈ T) (hs : Separate T M)
    (hr : Recognizes x t M) {a : Finset I} (he : ∀ i ∈ T, x Finset.univ i = x a i) :
    a = Finset.univ := by
  obtain ⟨y,hy,hy'⟩ := hr.2.2
  obtain ⟨z,hz⟩ := hr.1 a
  obtain ⟨u,hu,hu'⟩ := transfer hs hy hz he
  exact hr.2.1 _ _ hu ((hu' t ht).trans hy')

/-- No target component containing at most one additional input wire
can recognize the conjunction on all the controls. -/
theorem small {T : Finset W} (ht : t ∈ T) (hT : T.card ≤ 2) (hs : Separate T M)
    (hl : Labels x) (hz : ∀ a, x a t = false) : ¬ Recognizes x t M := by
  intro hr
  have h : (T.erase t).card ≤ 1 := by
    have := Finset.card_erase_add_one ht
    omega
  obtain ⟨i,hi⟩ : ∃ i, ∀ j ∈ T, j = t ∨ j = i := by
    rcases (T.erase t).eq_empty_or_nonempty with he|⟨i,hi⟩
    · refine ⟨t,fun j hj => Or.inl ?_⟩
      by_contra hn
      have : j ∈ T.erase t := Finset.mem_erase.mpr ⟨hn,hj⟩
      simp [he] at this
    · refine ⟨i,fun j hj => or_iff_not_imp_left.mpr (fun h' => ?_)⟩
      exact Finset.card_le_one.mp h j (Finset.mem_erase.mpr ⟨h',hj⟩) i hi
  obtain ⟨S,hs',hx⟩ := hl i
  apply hs'
  apply determines ht hs hr
  intro j hj
  rcases hi j hj with rfl | rfl
  · rw [hz,hz]
  · rw [hx S,ite_eq_left (Finset.Subset.refl _)]

omit [DecidableEq W] in
/-- Two labels that jointly identify the full address realize the four
Boolean input pairs, even when their defining sets overlap. -/
theorem all_pairs (hl : Labels x) (i j : W)
    (hi : ∀ a, x a i = x Finset.univ i → x a j = x Finset.univ j → a = Finset.univ) :
    (x Finset.univ i,x Finset.univ j) = (true,true) ∧
      ∀ u : Pair, ∃ a, (x a i,x a j) = u := by
  obtain ⟨S,hS,hs⟩ := hl i
  obtain ⟨T,hT,ht⟩ := hl j
  have hsi : x S i = x Finset.univ i := (hs S).trans (ite_eq_left (Finset.Subset.refl _))
  have htj : x T j = x Finset.univ j := (ht T).trans (ite_eq_left (Finset.Subset.refl _))
  have hsj : x S j ≠ x Finset.univ j := fun h => hS (hi S hsi h)
  have hti : x T i ≠ x Finset.univ i := fun h => hT (hi T h htj)
  have ht' : ¬ T ⊆ S := fun h => hsj ((ht S).trans (ite_eq_left h))
  have hs' : ¬ S ⊆ T := fun h => hti ((hs T).trans (ite_eq_left h))
  have h₁ : x S j = false := (ht S).trans (ite_eq_right ht')
  have h₂ : x T i = false := (hs T).trans (ite_eq_right hs')
  have h₃ : x Finset.univ i = true := by
    cases e : x Finset.univ i
    · exact (hti (h₂.trans e.symm)).elim
    · rfl
  have h₄ : x Finset.univ j = true := by
    cases e : x Finset.univ j
    · exact (hsj (h₁.trans e.symm)).elim
    · rfl
  have h₅ : x ∅ i = false := (hs ∅).trans
    (ite_eq_right fun h => hs' (h.trans (Finset.empty_subset _)))
  have h₆ : x ∅ j = false := (ht ∅).trans
    (ite_eq_right fun h => ht' (h.trans (Finset.empty_subset _)))
  refine ⟨by rw [h₃,h₄], ?_⟩
  rintro ⟨a,b⟩
  cases a <;> cases b
  · exact ⟨∅,by rw [h₅,h₆]⟩
  · exact ⟨T,by rw [h₂,htj,h₄]⟩
  · exact ⟨S,by rw [hsi,h₃,h₁]⟩
  · exact ⟨Finset.univ,by rw [h₃,h₄]⟩

end Qatlib.Papers.RiemannQITE25.MainResults.FlagAddress
