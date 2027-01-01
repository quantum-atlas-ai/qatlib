/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.CzSlots

/-!
# Parallel execution of disjoint gate blocks

Each block is a row of instructions in chronological order. If distinct
rows use disjoint wires, transposing the array and executing it column by
column preserves every gate occurrence and the full program matrix.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.GateColumns

open Matrix
open BondCZ CzSlots

variable {n : ℕ} {α : Type}

/-- Execute the blocks one after the other. -/
def rows (xs : List α) (fs : List (α → Instruction n)) : List (Instruction n) :=
  xs.flatMap fun x => fs.map (fun f => f x)

/-- Execute each position of the block on all its addresses simultaneously. -/
def columns (xs : List α) (fs : List (α → Instruction n)) : List (List (Instruction n)) :=
  fs.map fun f => xs.map f

private theorem collect_first (xs : List α) (f : α → Instruction n)
    (g : α → List (Instruction n))
    (h : xs.Pairwise (fun x y => ∀ i ∈ g x, Disjoint (wires i) (wires (f y)))) :
    (xs.map f ++ xs.flatMap g).Perm (xs.flatMap fun x => f x :: g x) ∧
    program (xs.map f ++ xs.flatMap g) = program (xs.flatMap fun x => f x :: g x) := by
  induction xs with
  | nil => exact ⟨.refl _,rfl⟩
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp h
    obtain ⟨hp,he⟩ := ih ht
    have hc : Commute (program (g x)) (program (xs.map f)) := by
      apply program_commute
      intro i hi j hj
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
      exact hx y hy i hi
    simp only [List.map_cons, List.flatMap_cons, List.cons_append]
    constructor
    · exact List.Perm.cons _ ((List.perm_append_comm_assoc _ _ _).trans (hp.append_left _))
    · rw [program_cons, program_cons, program_append, program_append, program_append,
        ← he, program_append, mul_assoc (program (xs.flatMap g)),
        mul_assoc (program (xs.flatMap g)), hc.eq]
      simp only [mul_assoc]

/-- Assemble a parallel program from equal-length rows of disjoint gates.
The rows may have different addresses and angles. -/
theorem by_columns (xs : List α) (fs : List (α → Instruction n))
    (h : xs.Pairwise fun x y => ∀ f ∈ fs, ∀ g ∈ fs, Disjoint (wires (f x)) (wires (g y)))
    (hl : ∀ g ∈ rows xs fs, Legal g) : Schedules (columns xs fs) (rows xs fs) := by
  induction fs with
  | nil =>
    have hr : rows xs ([] : List (α → Instruction n)) = [] := by
      simp only [rows, List.map_nil, List.flatMap_def, List.flatten_eq_nil_iff,
        List.forall_mem_map, implies_true]
    exact ⟨hl,by simp [columns], by simp [columns, hr], by simp [columns, hr]⟩
  | cons f fs ih =>
    have ht := ih (h.imp (fun hxy g hg k hk =>
      hxy g (List.mem_cons_of_mem _ hg) k (List.mem_cons_of_mem _ hk))) (by
        intro i hi
        obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp hi
        exact hl i (List.mem_flatMap.mpr ⟨x,hx,List.mem_cons_of_mem _ hi⟩))
    have hp : Parallel (xs.map f) := List.pairwise_map.mpr
      (h.imp fun hxy => hxy f List.mem_cons_self f List.mem_cons_self)
    have hm := collect_first xs f (fun x => fs.map fun k => k x) (h.imp (by
      intro x y hxy i hi
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
      exact hxy k (List.mem_cons_of_mem _ hk) f List.mem_cons_self))
    change Schedules (xs.map f :: columns xs fs) (rows xs (f :: fs))
    refine ⟨hl, List.forall_mem_cons.mpr ⟨hp,ht.parallel⟩, ?_, ?_⟩
    · rw [List.flatten_cons]
      exact (ht.perm.append_left _).trans hm.1
    · rw [List.flatten_cons, program_append, ht.action, ← program_append]
      exact hm.2

/-- Reordering a set of commuting whole blocks also preserves its product.
This permits grouping overlapping diagonal bonds by parity before applying
the column schedule within each matching. -/
theorem reorder {xs ys : List α} (g : α → List (Instruction n)) (h : xs.Perm ys)
    (hc : ∀ i j, Commute (program (g i)) (program (g j))) :
    program (xs.flatMap g) = program (ys.flatMap g) := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.flatMap_cons, List.flatMap_cons, program_append, program_append, ih]
  | swap x y l =>
    simp only [List.flatMap_cons, program_append, mul_assoc, (hc x y).eq]
  | trans _ _ h1 h2 => exact h1.trans h2

end Qatlib.Papers.GroundDBrak24.MainResults.GateColumns
