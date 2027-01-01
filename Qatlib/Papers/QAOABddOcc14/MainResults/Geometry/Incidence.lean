/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Triple
public import Qatlib.Papers.QAOABddOcc14.MainResults.Aggregate
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Incidence sets with exactly one marked bit in Equations (15)–(25)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Incidence

variable {n : ℕ}

variable (T : Finset (Triple n)) (p : Triple n)

/-- The equations containing a specified bit. -/
def through (i : Fin n) := T.filter fun q => i ∈ q.sites

/-- Degree constraint independent of the assignment of signs. -/
def bounded (D : ℕ) := ∀ i, (through T i).card ≤ D+1

/-- The geometric incidence test agrees with the original instance model. -/
theorem bounded_iff (A : E3Instance n) (D : ℕ) :
    bounded (presentTriples A) D ↔ A.BoundedOccurrence D := by
  simp only [bounded,through,presentTriples,Finset.filter_filter,
    Triple.mem_sites,E3Instance.BoundedOccurrence]

/-- The exterior terms that survive a three-bit flip besides the
central triple itself. -/
def near := T.filter fun q => (q.sites ∩ p.sites).card = 1

/-- Membership in the surviving neighbourhood. -/
theorem mem_near (q : Triple n) :
    q ∈ near T p ↔ q ∈ T ∧ (q.sites ∩ p.sites).card = 1 := Finset.mem_filter

/-- The central triple has three marked sites. -/
theorem self_notMem : p ∉ near T p := by
  simp [mem_near,p.sites_card]

/-- On a three-site support, three common bits force equality. -/
theorem full_iff (q : Triple n) :
    (q.sites ∩ p.sites).card = 3 ↔ q = p := by
  constructor
  · intro h
    have hs := Finset.eq_of_subset_of_card_le
      (show q.sites ∩ p.sites ⊆ q.sites from Finset.inter_subset_left) (by rw [q.sites_card,h])
    have ht := Finset.eq_of_subset_of_card_le
      (show q.sites ∩ p.sites ⊆ p.sites from Finset.inter_subset_right) (by rw [p.sites_card,h])
    exact Triple.sites_injective (hs.symm.trans ht)
  · rintro rfl
    rw [Finset.inter_self,Triple.sites_card]

/-- Exactly the central triple and its one-site neighbours have odd
intersection with the marked sites. -/
theorem odd_iff (q : Triple n) :
    Odd (q.sites ∩ p.sites).card ↔ q = p ∨ (q.sites ∩ p.sites).card = 1 := by
  have h : (q.sites ∩ p.sites).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq q.sites_card
  rw [← full_iff,Nat.odd_iff]
  omega

end Qatlib.Papers.QAOABddOcc14.MainResults.Incidence
