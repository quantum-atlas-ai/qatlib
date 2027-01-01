/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Induced
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponentially many long odd cycles with a common edge

Count vertex sets of induced cycles. This removes all ambiguity
from the choice of base point, direction and any extra chords.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops

open SimpleGraph

variable {m : ℕ}

/-- The vertex sets in the explicit family. -/
def collection (m : ℕ) := Finset.univ.image (support (m := m))

/-- The family includes two choices at each cell. -/
theorem count (m : ℕ) : (collection m).card = 2^(m+1) := by
  rw [collection,Finset.card_image_of_injective _ (support_injective m),
    Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

/-- Every selected cycle uses exactly seven vertices of each cell. -/
theorem length {S : Finset (Vertex m)} (h : S ∈ collection m) : S.card = 7*(m+1) := by
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
  rw [support,Finset.card_image_of_injective _ (induced s).injective,
    Finset.card_univ,Fintype.card_fin]
  ring

/-- The support is that of a chordless odd cycle of length at least seven. -/
def LongOdd {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :=
  7 ≤ S.card ∧ Odd S.card ∧ ∃ e : cycleGraph S.card ↪g G, S = Finset.univ.image e

/-- Odd numbers of cells yield long odd cycles for every choice. -/
theorem odd_cycles (ho : Odd (m+1)) {S : Finset (Vertex m)} (h : S ∈ collection m) :
    LongOdd (graph m) S := by
  rw [LongOdd,length h,show 7*(m+1) = 7*m+7 by ring]
  refine ⟨by omega,?_,?_⟩
  · rw [show 7*m+7 = 7*(m+1) by ring]
    exact Odd.mul (by decide : Odd 7) ho
  · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨induced s,rfl⟩

/-- Every cell contributes its port and its exit, regardless of the choice. -/
theorem common_vertices (j : Fin (m+1)) {S : Finset (Vertex m)} (h : S ∈ collection m) :
    (j,false,0) ∈ S ∧ (j,false,14) ∈ S := by
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
  have hm (i : Fin 7) : place s (j,i) ∈ support s := by
    refine Finset.mem_image.mpr ⟨(address m).symm (j,i),Finset.mem_univ _,?_⟩
    change place s (address m ((address m).symm (j,i))) = _
    rw [Equiv.apply_symm_apply]
  have he : ∀ b, pick b 6 = 14 := by decide
  have ht : ∀ b, pick b 0 = 0 := by decide
  simpa only [place,he,ht] using And.intro (hm 0) (hm 6)

/-- The entire exponential family shares the same closing edge. -/
theorem common_edge (m : ℕ) :
    ∃ u v, (graph m).Adj u v ∧ ∀ S ∈ collection m, u ∈ S ∧ v ∈ S := by
  refine ⟨(Fin.last m,false,14),(0,false,0),?_,fun _ h =>
    ⟨(common_vertices (Fin.last m) h).2,(common_vertices 0 h).1⟩⟩
  refine ⟨0,?_⟩
  have he : Fin.last m + 1 = 0 := Fin.ext (by rw [Fin.val_add_one]; simp)
  change (Fin.last m+1,false,(0:Fin 15)) = _
  rw [he]

/-- An exponential lower bound counting all long odd induced cycle supports. -/
theorem many (ho : Odd (m+1)) :
    ∃ S : Finset (Finset (Vertex m)), S.card = 2^(m+1) ∧
      (∀ s ∈ S, s.card = 7*(m+1) ∧ LongOdd (graph m) s) ∧
      ∃ u v, (graph m).Adj u v ∧ ∀ s ∈ S, u ∈ s ∧ v ∈ s :=
  ⟨collection m,count m,fun _ h => ⟨length h,odd_cycles ho h⟩,common_edge m⟩

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops
