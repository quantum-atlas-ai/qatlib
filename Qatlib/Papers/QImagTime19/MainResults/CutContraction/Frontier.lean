/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Work

@[expose] public section

/-!
# The cut width of an ordered local factorization

Each local filter in arXiv:1901.07653v3, Eqs. (23) and (36), is
introduced at its leftmost site. Repeated occurrences of the same
support do not create new sites in the boundary.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Resource.DenseElimination

variable {N : ℕ} {J : Type} [Fintype J] {S : J → Finset (Fin N)}


/-- Future labels needed by at least one factor already started. -/
def frontier (S : J → Finset (Fin N)) (t : ℕ) : Finset (Fin N) := by
  classical
  exact univ.filter fun i => t ≤ i.val ∧ ∃ j, i ∈ S j ∧ ∃ l ∈ S j, l.val < t

/-- Membership is exactly the existence of a support crossing this cut. -/
theorem mem_frontier {t : ℕ} {i : Fin N} :
    i ∈ frontier S t ↔ t ≤ i.val ∧ ∃ j, i ∈ S j ∧ ∃ l ∈ S j, l.val < t := by
  classical
  simp [frontier]

/-- Boundary schedules associated to the physical support sets. -/
def cuts (S : J → Finset (Fin N)) : Cuts N where
  live := frontier S
  future _ _ h := (mem_frontier.mp h).1
  keep i j h hj := by
    obtain ⟨ht,a,ha,l,hl,he⟩ := mem_frontier.mp h
    exact mem_frontier.mpr ⟨by omega, a, ha, l, hl, by omega⟩

/-- At most w distinct sites are kept across each cut. -/
def Width (S : J → Finset (Fin N)) (w : ℕ) : Prop :=
  ∀ t ≤ N, (frontier S t).card ≤ w

/-- No two sites touched by the same factor have labels differing
by more than w in the chosen site order. -/
def Span (S : J → Finset (Fin N)) (w : ℕ) : Prop :=
  ∀ a i, i ∈ S a → ∀ j ∈ S a, j.val ≤ i.val + w

/-- A one-dimensional range bound implies the same cut width,
independently of the number or order of filter occurrences. -/
theorem Span.width {w : ℕ} (h : Span S w) : Width S w := by
  intro t _
  have hb (i : Fin N) (hi : i ∈ frontier S t) : t ≤ i.val ∧ i.val < t+w := by
    obtain ⟨ht,a,ha,l,hl,he⟩ := mem_frontier.mp hi
    have := h a l hl i ha
    exact ⟨ht, by omega⟩
  have hu : (frontier S t).card ≤ (range w).card := by
    refine card_le_card_of_injOn (fun i => i.val - t) ?_ ?_
    · intro i hi
      have := hb i hi
      exact mem_range.mpr (show i.val - t < w by omega)
    intro i hi j hj he
    have h₁ := hb i hi
    have h₂ := hb j hj
    exact Fin.ext (by dsimp only at he; omega)
  rwa [card_range] at hu

/-- Time labels that touch a given site. -/
def touches (S : J → Finset (Fin N)) (i : Fin N) := univ.filter fun a => i ∈ S a

/-- Bound on the number of local updates seen at each site. -/
def Load (S : J → Finset (Fin N)) (r : ℕ) : Prop := ∀ i, (touches S i).card ≤ r

variable (h : ∀ a, (S a).Nonempty)

/-- Assign each nonempty factor to its first site. -/
def owner (a : J) := (S a).min' (h a)

/-- List the factors to introduce at a given site. -/
def arrivals (i : Fin N) : Finset J := univ.filter fun a => owner h a = i

/-- The number of incoming factors is bounded by the site's load. -/
theorem arrivals_le {r : ℕ} (hr : Load S r) (i : Fin N) : (arrivals h i).card ≤ r := by
  refine le_trans (card_le_card ?_) (hr i)
  intro a ha
  rw [← (mem_filter.mp ha).2]
  exact mem_filter.mpr ⟨mem_univ _, min'_mem _ _⟩

/-- Every other site of a newly introduced factor is present in the
next boundary table. -/
theorem available {i j : Fin N} {a : J} (ha : a ∈ arrivals h i)
    (hj : j ∈ S a) (hne : j ≠ i) : j ∈ frontier S (i.val+1) := by
  have he := (mem_filter.mp ha).2
  have hi : i ∈ S a := he ▸ min'_mem _ _
  have hle : i ≤ j := he ▸ min'_le _ _ hj
  exact mem_frontier.mpr ⟨by omega, a, hj, i, hi, Nat.lt_succ_self _⟩

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
