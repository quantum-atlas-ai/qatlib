/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.GraphSearch.DistanceShells
public import Qatlib.Foundations.Search.Walks.WalkReduction.JohnsonBridge
public import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointed Johnson graphs on either ground set

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
variable {n k d : ℕ} {u v w : JohnsonVertex n k}

open JohnsonBridge
open scoped symmDiff

/-- A labeling taking the first summand onto the points of any specified mark. -/
def label (w : JohnsonVertex n k) : JohnsonGround n k ≃ Fin n :=
  let a : Fintype.card {i : Fin n // i ∈ w.val} = k :=
    (Fintype.card_coe w.val).trans w.property
  let b : Fintype.card {i : Fin n // i ∉ w.val} = n-k := by
    rw [Fintype.card_subtype_compl (· ∈ w.val),a,Fintype.card_fin]
  (Equiv.sumCongr (Fintype.equivFinOfCardEq a).symm
    (Fintype.equivFinOfCardEq b).symm).trans (Equiv.sumCompl (· ∈ w.val))

/-- Every symbol in the first summand labels a point of the mark. -/
theorem label_mem (w : JohnsonVertex n k) (i : Fin k) :
    label w (.inl i) ∈ w.val := by
  unfold label
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
  exact Subtype.property _

/-- Push forward a subset, retaining exactly its cardinality. -/
def move (w : JohnsonVertex n k) : Vertex n k ≃ JohnsonVertex n k :=
  (label w).finsetCongr.subtypeEquiv (by
    intro s
    simp only [Equiv.finsetCongr_apply, Finset.card_map])

/-- The image of the canonical mark is the prescribed mark. -/
theorem move_marked (w : JohnsonVertex n k) : move w (marked n k) = w := by
  apply Subtype.ext
  refine Finset.eq_of_subset_of_card_le ?_
    (le_of_eq (w.property.trans (move w (marked n k)).property.symm))
  change (johnsonMarked n k).map (label w).toEmbedding ⊆ w.val
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact label_mem w i

/-- Relabeling preserves the number of exchanged symbols. -/
theorem move_distance (w : JohnsonVertex n k) (x y : Vertex n k) :
    exchangeDistance (move w x) (move w y) = (x.val \ y.val).card := by
  change ((x.val.map (label w).toEmbedding) \ y.val.map (label w).toEmbedding).card = _
  rw [← Finset.map_sdiff, Finset.card_map]

/-- The distance to an arbitrary mark is the complement of its overlap. -/
theorem move_layer (w : JohnsonVertex n k) (x : Vertex n k) :
    exchangeDistance (move w x) w = distanceLayer x := by
  have h := move_distance w x (marked n k)
  rw [move_marked, Finset.card_sdiff, Finset.inter_comm, x.property] at h
  exact h

/-- The one-exchange and the two-element symmetric-difference graphs agree. -/
theorem move_adj (w : JohnsonVertex n k) (x y : Vertex n k) :
    (johnsonGraph n k).Adj (move w x) (move w y) ↔ (graph n k).Adj x y := by
  change exchangeDistance _ _ = 1 ↔ (x.val ∆ y.val).card = 2
  have hd : Disjoint (x.val \ y.val) (y.val \ x.val) :=
    Finset.disjoint_left.mpr fun _ h g => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp g).1
  rw [move_distance, Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
  have h := Finset.card_sdiff_add_card_inter x.val y.val
  have l := Finset.card_sdiff_add_card_inter y.val x.val
  rw [x.property] at h
  rw [Finset.inter_comm, y.property] at l
  omega

/-- An isomorphism onto the original vertex set, with the chosen marked vertex. -/
def pointed (w : JohnsonVertex n k) : (graph n k) ≃g (johnsonGraph n k) where
  toEquiv := move w
  map_rel_iff' := move_adj w _ _

/-- Vertex transitivity of the concrete Johnson graph. -/
theorem transitive (u v : JohnsonVertex n k) :
    ∃ e : (johnsonGraph n k) ≃g (johnsonGraph n k), e u = v := by
  refine ⟨(pointed u).symm.trans (pointed v),?_⟩
  change move v ((move u).symm u) = v
  have h := (move u).symm_apply_apply (marked n k)
  rw [move_marked] at h
  rw [h,move_marked]

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
