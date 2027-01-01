/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Program

@[expose] public section

/-!
# Scheduling the phase layer by color

The classes of a finite coloring partition the actual clauses.
Grouping the commuting phases by color preserves the matrix
product. Disjoint wires within each class make that group one slot.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Parallel

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Schedule Matrix

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (color : I → K)

/-- Indices carrying a given color. -/
def batch (c : K) := (Finset.univ.filter fun i => color i = c).toList

omit [Fintype K] [DecidableEq I] in
/-- Each occurrence in a group has exactly the specified color. -/
theorem mem_batch (c : K) (i : I) : i ∈ batch color c ↔ color i = c := by
  simp [batch]

/-- The serial order underlying execution of the groups. -/
def order := Finset.univ.toList.flatMap (batch color)

omit [DecidableEq I] in
/-- Within each batch and across batches there are no duplicate gates. -/
theorem nodup : (order color).Nodup := by
  rw [order,List.nodup_flatMap]
  refine ⟨fun _ _ => Finset.nodup_toList _,?_⟩
  refine List.Pairwise.imp ?_ (Finset.univ : Finset K).nodup_toList
  intro a b hab i hi hj
  exact hab (((mem_batch color a i).mp hi).symm.trans ((mem_batch color b i).mp hj))

/-- No phase is skipped. -/
theorem all_indices : (order color).toFinset = Finset.univ := by
  ext i
  simp [order,mem_batch]

/-- Total number of physical phase gates. -/
theorem order_length : (order color).length = Fintype.card I := by
  rw [← List.toFinset_card_of_nodup (nodup color),all_indices,Finset.card_univ]

variable {V : Type} [Fintype V] [DecidableEq V] (C : Clauses V I) (γ : ℝ)

/-- Physical phase operations grouped into one slot per color. -/
def slots : List (List (Operation V)) :=
  Finset.univ.toList.map fun c =>
    (batch color c).map fun i => (C.wires i,evolve γ (driver (C.score i)))

omit [DecidableEq I] in
/-- Flattening produces exactly the ordinary serial word in color order. -/
theorem slots_word : word (slots color C γ) = word (C.serial γ (order color)) := by
  have he (L : List I) : (C.serial γ L).flatten =
      L.map (fun i => (C.wires i,evolve γ (driver (C.score i)))) := by
    unfold Clauses.serial
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [word,word,he]
  simp only [slots,order,List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def]

/-- Complete certificate of the grouped cost layer, retaining the
actual number of time slots and the original number of gates. -/
theorem slots_run {k : ℕ} (hk : ∀ i, (C.wires i).card ≤ k)
    (hs : ∀ i j, color i = color j → i ≠ j → Disjoint (C.wires i) (C.wires j)) :
    Runs k (slots color C γ) (evolve γ (driver C.cost)) (Fintype.card K) (Fintype.card I) := by
  have hr := C.serial_runs γ (order color) (nodup color) hk
  rw [all_indices,← C.driver_sum,order_length] at hr
  refine ⟨?_,by simp [slots],by rw [slots_word,hr.size],fun x => by rw [slots_word,hr.run]⟩
  intro L hL
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hL
  constructor
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (show (batch color c).Nodup from Finset.nodup_toList _)
    intro i j hi hj hij
    exact hs i j (((mem_batch color c i).mp hi).trans ((mem_batch color c j).mp hj).symm) hij
  · intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨hk i,evolve_unitary _ (driver_hermitian _),(C.driver_local i).evolution _⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Parallel
