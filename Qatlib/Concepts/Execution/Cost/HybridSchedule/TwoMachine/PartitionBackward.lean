/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Cost.HybridSchedule.TwoMachine.PartitionForward

/-!
# Schedule construction from a two-machine partition

The witness packs each machine's jobs from time two in the original index
order. Measurements start at time zero on their dedicated quantum machines,
and the unit feedback operations run from time one to time two.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Concepts.HybridSchedule.TwoMachine

/-- Pack each machine's jobs in index order, with both quantum operations at the start. -/
def witness (jobs : List Nat) (machine : Nat → Bool) : Schedule where
  startM := fun _ => 0
  startC := fun i => 2 + loadBefore jobs machine (machine i) i
  machine := machine

/-- Prefix loads are nondecreasing because each additional duration is a natural number. -/
private theorem loadBefore_mono (jobs : List Nat) (machine : Nat → Bool) (m : Bool)
    {i j : Nat} (h : i ≤ j) : loadBefore jobs machine m i ≤ loadBefore jobs machine m j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [loadBefore_succ]
    omega

/-- Job `i` completes at time two plus its machine's load through index `i`. -/
private theorem witness_end (jobs : List Nat) (machine : Nat → Bool) (i : Nat) :
    (witness jobs machine).startC i + duration jobs i =
      2 + loadBefore jobs machine (machine i) (i + 1) := by
  simp [witness, loadBefore_succ, Nat.add_assoc]

/-- Each job in the witness completes within the window when both machine loads fit. -/
private theorem witness_end_le (jobs : List Nat) (machine : Nat → Bool) (B : Nat)
    (hload : ∀ m, machineLoad jobs machine m ≤ B) (i : Nat) (hi : i < jobs.length) :
    (witness jobs machine).startC i + duration jobs i ≤ B + 2 := by
  rw [witness_end, Nat.add_comm B 2]
  have h := loadBefore_mono jobs machine (machine i) (Nat.succ_le_of_lt hi)
  exact Nat.add_le_add_left (Nat.le_trans h (hload (machine i))) 2

/-- An assignment with both loads at most `B` yields a feasible schedule at deadline `B + 2`. -/
theorem witness_feasible (jobs : List Nat) (machine : Nat → Bool) (B : Nat)
    (hload : ∀ m, machineLoad jobs machine m ≤ B) : Feasible jobs B (witness jobs machine) := by
  constructor
  · intro i hi
    exact ⟨by simp [witness], witness_end_le jobs machine B hload i hi⟩
  · intro i j _ _ hm hne
    change machine i = machine j at hm
    have ordered (k l : Nat) (hlt : k < l) (heq : machine k = machine l) :
        (witness jobs machine).startC k + duration jobs k ≤ (witness jobs machine).startC l := by
      rw [witness_end, heq]
      exact Nat.add_le_add_left
        (loadBefore_mono jobs machine (machine l) (Nat.succ_le_of_lt hlt)) 2
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl (ordered i j h hm)
    · exact Or.inr (ordered j i h hm.symm)

/-- Maximum classical completion time of the witness, with value zero for an empty instance. -/
def witnessMakespan (jobs : List Nat) (machine : Nat → Bool) : Nat :=
  (List.range jobs.length).foldr
    (fun i acc => max ((witness jobs machine).startC i + duration jobs i) acc) 0

/-- The witness makespan is at most `B + 2` when both machine loads are at most `B`. -/
theorem witness_makespan_le (jobs : List Nat) (machine : Nat → Bool) (B : Nat)
    (hload : ∀ m, machineLoad jobs machine m ≤ B) : witnessMakespan jobs machine ≤ B + 2 := by
  unfold witnessMakespan
  have bounded (indices : List Nat) (hidx : ∀ i ∈ indices, i < jobs.length) :
      indices.foldr (fun i acc => max ((witness jobs machine).startC i + duration jobs i) acc) 0 ≤
        B + 2 := by
    induction indices with
    | nil => simp
    | cons i rest ih =>
      exact Nat.max_le.2 ⟨witness_end_le jobs machine B hload i (hidx i (by simp)),
        ih (fun j hj => hidx j (List.mem_cons_of_mem i hj))⟩
  exact bounded _ (fun i hi => List.mem_range.mp hi)

/-- For total work `2 * B`, a schedule at deadline `B + 2` exists exactly when
the job indices admit an assignment with both machine loads equal to `B`. -/
theorem feasible_iff_partition (jobs : List Nat) (B : Nat) (hB : jobs.sum = 2 * B) :
    (∃ s, Feasible jobs B s) ↔
      ∃ machine : Nat → Bool, machineLoad jobs machine false = B ∧ machineLoad jobs machine true = B := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s.machine, partition_of_feasible jobs B hB s hs⟩
  · rintro ⟨machine, h0, h1⟩
    refine ⟨witness jobs machine, witness_feasible jobs machine B ?_⟩
    intro m
    cases m
    · exact Nat.le_of_eq h0
    · exact Nat.le_of_eq h1

end Qatlib.Concepts.HybridSchedule.TwoMachine
