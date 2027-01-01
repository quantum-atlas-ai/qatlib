/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.Independent

@[expose] public section

/-!
# Size of the dependency neighbourhood in the measurement layer
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Physical



open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Matrix
open Qatlib.Papers.QAOACSP16.TypicalQaoa
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V J : Type} [DecidableEq V] [Fintype J]
  (C : Clauses V J)

/-- All clauses reading a particular bit. -/
def incident (v : V) := Finset.univ.filter fun j => v ∈ C.wires j

/-- Every adjacent pair shares a site. -/
theorem adjacent_iff (i j : J) :
    j ∈ adjacent C i ↔ ∃ v ∈ C.wires j, v ∈ C.wires i := by
  simp only [adjacent,Finset.mem_filter,Finset.mem_univ,true_and,Finset.not_disjoint_iff]

/-- A two-way adjacency relation. -/
theorem adjacent_comm (i j : J) : j ∈ adjacent C i ↔ i ∈ adjacent C j := by
  rw [adjacent_iff,adjacent_iff]
  exact exists_congr fun _ => and_comm

/-- All wires touched by a pulled-back clause belong to a clause
adjacent to the original center. -/
theorem zone_iff (v : V) (i : J) :
    v ∈ zone C i ↔ ∃ j ∈ adjacent C i, v ∈ C.wires j := by
  rw [zone,Finset.mem_union,Finset.mem_biUnion]
  exact ⟨fun h => h.elim (fun hv =>
    ⟨i,(adjacent_iff _ _ _).mpr ⟨v,hv,hv⟩,hv⟩) id,Or.inr⟩

variable [DecidableEq J]

/-- All clauses reachable in three adjacency steps. -/
def linked (i : J) := (adjacent C i).biUnion fun j => (adjacent C j).biUnion (adjacent C)

/-- Two overlapping readout zones give a clause path of length three. -/
theorem zone_disjoint (i j : J) (h : j ∉ linked C i) :
    Disjoint (zone C i) (zone C j) := by
  refine Finset.disjoint_left.mpr fun v hv hw => h ?_
  obtain ⟨p,hp,vp⟩ := (zone_iff C _ _).mp hv
  obtain ⟨q,hq,vq⟩ := (zone_iff C _ _).mp hw
  exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_biUnion.mpr
    ⟨q,(adjacent_iff C _ _).mpr ⟨v,vq,vp⟩,(adjacent_comm C _ _).mp hq⟩⟩

variable {k d : ℕ} (hk : ∀ i, (C.wires i).card ≤ k) (hd : ∀ v, (incident C v).card ≤ d)

include hk hd in
/-- At most kd equations touch the center, including the center when
it has nonempty support. -/
theorem adjacent_card (i : J) : (adjacent C i).card ≤ k*d := by
  have he : adjacent C i ⊆ (C.wires i).biUnion (incident C) := by
    intro j hj
    obtain ⟨v,hv,hw⟩ := (adjacent_iff C i j).mp hj
    exact Finset.mem_biUnion.mpr ⟨v,hw,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  exact (Finset.card_le_card he).trans
    ((linked_card_le _ _ hd).trans (Nat.mul_le_mul_right _ (hk i)))

include hk hd in
/-- The number of potentially dependent scores per readout is independent
of the number of equations at fixed arity and degree. -/
theorem linked_card (i : J) : (linked C i).card ≤ (k*d)^3 := by
  have h := adjacent_card C hk hd
  have h₂ (j : J) : ((adjacent C j).biUnion (adjacent C)).card ≤ k*d*(k*d) :=
    (linked_card_le _ _ h).trans (Nat.mul_le_mul_right _ (h j))
  refine (linked_card_le _ _ h₂).trans ?_
  exact (Nat.mul_le_mul_right _ (h i)).trans_eq (by ring)

end Qatlib.Papers.QAOABddOcc14.MainResults.Physical
