/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.StateNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Three-site supports for the phase differences in (8)–(25)

A clause is indexed by the increasing enumeration of its three bits.
It is useful to track its support as a set when correlating signs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults

variable {n : ℕ}

/-- The set of sites read by an ordered clause. -/
def Triple.sites (p : Triple n) : Finset (Fin n) :=
  {p.first,p.second,p.third}

namespace Triple

/-- The first two sites are in strict order. -/
theorem first_lt (p : Triple n) : p.first < p.second := p.2.1

/-- The last two sites are in strict order. -/
theorem second_lt (p : Triple n) : p.second < p.third := p.2.2

/-- Membership expressed in the order of the source model. -/
theorem mem_sites (p : Triple n) (i : Fin n) :
    i ∈ p.sites ↔ i = p.first ∨ i = p.second ∨ i = p.third := by
  simp only [sites, Finset.mem_insert, Finset.mem_singleton]

/-- Every triple reads exactly three distinct bits. -/
theorem sites_card (p : Triple n) : p.sites.card = 3 := by
  simp [sites, p.first_lt.ne, p.second_lt.ne, (p.first_lt.trans p.second_lt).ne]

/-- The strictly increasing convention excludes parallel copies of a constraint. -/
theorem sites_injective : Function.Injective (sites (n := n)) := by
  intro a b h
  have h₁ (p q : Triple n) (e : p.sites = q.sites) : q.first ≤ p.first := by
    have h' : p.first ∈ q.sites := e ▸ (mem_sites p _).mpr (.inl rfl)
    rcases (mem_sites q _).mp h' with e'|e'|e'
    · exact e'.ge
    · exact e' ▸ q.first_lt.le
    · exact e' ▸ (q.first_lt.trans q.second_lt).le
  have h₃ (p q : Triple n) (e : p.sites = q.sites) : p.third ≤ q.third := by
    have h' : p.third ∈ q.sites := e ▸ (mem_sites p _).mpr (.inr (.inr rfl))
    rcases (mem_sites q _).mp h' with e'|e'|e'
    · rw [e']; exact (q.first_lt.trans q.second_lt).le
    · rw [e']; exact q.second_lt.le
    · exact e'.le
  have hx := le_antisymm (h₁ b a h.symm) (h₁ a b h)
  have hz := le_antisymm (h₃ a b h) (h₃ b a h.symm)
  have hm : a.second ∈ b.sites := h ▸ (mem_sites a _).mpr (.inr (.inl rfl))
  have hy : a.second = b.second := by
    rcases (mem_sites b _).mp hm with e|e|e
    · exact (a.first_lt.ne (hx.trans e.symm)).elim
    · exact e
    · exact (a.second_lt.ne (e.trans hz.symm)).elim
  exact Subtype.ext (Prod.ext hx (Prod.ext hy hz))

/-- Product of one factor per site, in source order. -/
theorem product {α : Type*} [CommMonoid α] (p : Triple n) (f : Fin n → α) :
    ∏ i ∈ p.sites, f i = f p.first * f p.second * f p.third := by
  simp [sites, p.first_lt.ne, p.second_lt.ne, (p.first_lt.trans p.second_lt).ne, mul_assoc]

end Triple

end Qatlib.Papers.QAOABddOcc14.MainResults
