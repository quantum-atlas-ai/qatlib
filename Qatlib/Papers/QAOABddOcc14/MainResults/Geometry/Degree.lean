/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Neighbors

@[expose] public section

/-!
# Locality counts for the two averages in Sections II and III
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Incidence

variable {n : ℕ}

variable {T : Finset (Triple n)} {p : Triple n} {D : ℕ}

/-- A surviving neighbouring equation must be counted at one of
the central sites, after erasing the central equation. -/
theorem near_subset (T : Finset (Triple n)) (p : Triple n) :
    near T p ⊆ p.sites.biUnion (fun i => (through T i).erase p) := by
  intro q h
  have hq : q ≠ p := fun e => self_notMem T p (e ▸ h)
  obtain ⟨hT,hc⟩ := (mem_near T p q).mp h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (q.sites ∩ p.sites).card by omega)
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_inter.mp hi
  exact Finset.mem_biUnion.mpr
    ⟨i,hi₂,Finset.mem_erase.mpr ⟨hq,Finset.mem_filter.mpr ⟨hT,hi₁⟩⟩⟩

/-- In (49), the exponent of the cosine is bounded by 3D. -/
theorem near_card (hb : bounded T D) (hp : p ∈ T) : (near T p).card ≤ 3*D := by
  exact (Finset.card_le_card (near_subset T p)).trans (touching_card hb hp)

/-- The active signs for a clause, including its own sign. -/
def group (T : Finset (Triple n)) (p : Triple n) := insert p (near T p)

/-- A group consists entirely of present clauses when its center is present. -/
theorem group_subset (hp : p ∈ T) : group T p ⊆ T := by
  exact Finset.insert_subset hp (Finset.filter_subset _ _)

/-- One plus the bound on the degree in the auxiliary incidence graph. -/
theorem group_card (hb : bounded T D) (hp : p ∈ T) : (group T p).card ≤ 3*D+1 := by
  rw [group,Finset.card_insert_of_notMem (self_notMem T p)]
  exact Nat.add_le_add_right (near_card hb hp) 1

/-- Interacting pairs are symmetric in the two centers. -/
theorem group_symm {q : Triple n} (hp : p ∈ T) (hq : q ∈ T) :
    q ∈ group T p ↔ p ∈ group T q := by
  simp only [group,Finset.mem_insert,mem_near,hp,hq,true_and,Finset.inter_comm q.sites,
    eq_comm (a := q) (b := p)]

end Qatlib.Papers.QAOABddOcc14.MainResults.Incidence
