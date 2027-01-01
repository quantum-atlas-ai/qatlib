/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Incidence
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-!
# Counting every touching clause before cancellation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Incidence

variable {n : ℕ}

variable {T : Finset (Triple n)} {p : Triple n} {D : ℕ}

/-- Every other equation incident to the central triple, including those
that disappear only after conjugation. -/
def touching (T : Finset (Triple n)) (p : Triple n) :=
  p.sites.biUnion fun i => (through T i).erase p

/-- Incidence description without restricting the size of the intersection. -/
theorem mem_touching {q : Triple n} :
    q ∈ touching T p ↔ q ∈ T ∧ q ≠ p ∧ (q.sites ∩ p.sites).Nonempty := by
  simp only [touching,Finset.mem_biUnion,Finset.mem_erase,through,Finset.mem_filter]
  constructor
  · rintro ⟨i,hi,hq,ht,hj⟩
    exact ⟨ht,hq,i,Finset.mem_inter.mpr ⟨hj,hi⟩⟩
  · rintro ⟨ht,hq,i,hi⟩
    obtain ⟨hj,hp⟩ := Finset.mem_inter.mp hi
    exact ⟨i,hp,hq,ht,hj⟩

/-- The pre-cancellation clause list still fits the 3D bound. -/
theorem touching_card (hb : bounded T D) (hp : p ∈ T) :
    (touching T p).card ≤ 3*D := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ p.sites, D := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hm : p ∈ through T i := Finset.mem_filter.mpr ⟨hp,hi⟩
      rw [Finset.card_erase_of_mem hm]
      exact Nat.sub_le_iff_le_add.mpr (hb i)
    _ = _ := by simp [p.sites_card]

/-- Bound the full set of external bits, counting even double overlaps. -/
theorem external_card (hb : bounded T D) (hp : p ∈ T) :
    ((touching T p).biUnion fun q => q.sites \ p.sites).card ≤ 6*D := by
  calc
    _ ≤ ∑ q ∈ touching T p, (q.sites \ p.sites).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ touching T p, 2 := by
      refine Finset.sum_le_sum fun q hq => ?_
      have h₀ := Finset.card_pos.mpr (mem_touching.mp hq).2.2
      have he := Finset.card_sdiff_add_card_inter q.sites p.sites
      rw [q.sites_card] at he
      omega
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul]
      have := touching_card hb hp
      omega

/-- Double counting yields m ≤ n(D+1)/3 for the full instance. -/
theorem total (hb : bounded T D) : 3 * T.card ≤ n*(D+1) := by
  have he : ∑ i : Fin n, (through T i).card = T.card * 3 := by
    simp only [through,Finset.card_filter]
    rw [Finset.sum_comm]
    simp [Triple.sites_card]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  simpa only [he,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin,
    mul_comm T.card] using h

end Qatlib.Papers.QAOABddOcc14.MainResults.Incidence
