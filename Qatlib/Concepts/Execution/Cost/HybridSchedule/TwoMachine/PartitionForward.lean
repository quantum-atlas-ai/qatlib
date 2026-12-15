/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

/-!
# Partition extraction from two-machine schedules

In this integer-time model, each chain has a dedicated quantum machine, a unit
measurement immediately followed by a unit feedback operation, and a job
on one of two classical machines. The classical deadline is `B + 2`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Concepts.HybridSchedule.TwoMachine

/-- Start times and classical machine assignments, indexed by job. -/
structure Schedule where
  startM : Nat → Nat
  startC : Nat → Nat
  machine : Nat → Bool

/-- Job duration at the given index, with value zero outside the instance. -/
def duration (jobs : List Nat) (i : Nat) : Nat := jobs[i]?.getD 0

/-- Each classical job follows its two unit quantum operations, meets the deadline,
and is ordered with respect to every distinct job on the same machine. -/
def Feasible (jobs : List Nat) (B : Nat) (s : Schedule) : Prop :=
  (∀ i, i < jobs.length →
    2 + s.startM i ≤ s.startC i ∧ s.startC i + duration jobs i ≤ B + 2) ∧
  (∀ i j, i < jobs.length → j < jobs.length → s.machine i = s.machine j → i ≠ j →
    s.startC i + duration jobs i ≤ s.startC j ∨
      s.startC j + duration jobs j ≤ s.startC i)

/-- Total duration assigned to machine `m` among the first `n` job indices. -/
def loadBefore (jobs : List Nat) (machine : Nat → Bool) (m : Bool) (n : Nat) : Nat :=
  (((List.range n).filter (fun i => machine i == m)).map (duration jobs)).sum

/-- Total duration assigned to machine `m` in the instance. -/
def machineLoad (jobs : List Nat) (machine : Nat → Bool) (m : Bool) : Nat :=
  loadBefore jobs machine m jobs.length

/-- The next index adds its duration exactly when assigned to this machine. -/
theorem loadBefore_succ (jobs : List Nat) (machine : Nat → Bool) (m : Bool) (n : Nat) :
    loadBefore jobs machine m (n + 1) = loadBefore jobs machine m n +
      (if machine n = m then duration jobs n else 0) := by
  by_cases h : machine n = m <;>
    simp [loadBefore, List.range_succ, List.filter_append, List.map_append,
      List.sum_append, h]

/-- The total of the two machine prefixes is the sum of the corresponding job prefix. -/
private theorem loadBefore_sum (jobs : List Nat) (machine : Nat → Bool) (n : Nat) :
    loadBefore jobs machine false n + loadBefore jobs machine true n = (jobs.take n).sum := by
  induction n with
  | zero => simp [loadBefore]
  | succ n ih =>
    rw [loadBefore_succ, loadBefore_succ, List.take_add_one, List.sum_append]
    cases he : jobs[n]? <;> cases machine n <;> simp [duration, he] <;> omega

/-- Two Boolean filters that cover the list may count an index twice, so the sum
of their loads bounds the original load from above. -/
private theorem sum_map_filter_le (d : Nat → Nat) (p q : Nat → Bool) (l : List Nat)
    (cover : ∀ i ∈ l, p i = true ∨ q i = true) :
    (l.map d).sum ≤ ((l.filter p).map d).sum + ((l.filter q).map d).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ht := ih (fun i hi => cover i (List.mem_cons_of_mem a hi))
    have ha := cover a (by simp)
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-- A duplicate-free list of pairwise ordered intervals in `[w, w + B]`
has total duration at most `B`. The fuel bounds the input list length. -/
private theorem load_le (start d : Nat → Nat) (fuel : Nat) (l : List Nat) (w B : Nat)
    (hlen : l.length ≤ fuel) (hnd : l.Nodup)
    (hstart : ∀ i ∈ l, w ≤ start i) (hend : ∀ i ∈ l, start i + d i ≤ w + B)
    (hdisj : ∀ i j, i ∈ l → j ∈ l → i ≠ j →
      start i + d i ≤ start j ∨ start j + d j ≤ start i) :
    (l.map d).sum ≤ B := by
  induction fuel generalizing l w B with
  | zero =>
    cases l with
    | nil => simp
    | cons a t => simp at hlen
  | succ fuel ih =>
    cases l with
    | nil => simp
    | cons a t =>
      have ha : a ∉ t := (List.nodup_cons.mp hnd).1
      have ht : t.Nodup := (List.nodup_cons.mp hnd).2
      have hlen' : t.length ≤ fuel := by simpa using hlen
      have haStart := hstart a (by simp)
      have haEnd := hend a (by simp)
      let left (i : Nat) : Bool := decide (start i + d i ≤ start a)
      let right (i : Nat) : Bool := decide (start a + d a ≤ start i)
      have hordered (p : Nat → Bool) (i j : Nat) (hi : i ∈ t.filter p)
          (hj : j ∈ t.filter p) (hne : i ≠ j) :=
        hdisj i j (List.mem_cons_of_mem a (List.mem_filter.mp hi).1)
          (List.mem_cons_of_mem a (List.mem_filter.mp hj).1) hne
      have hleft : ((t.filter left).map d).sum ≤ start a - w := by
        refine ih _ w (start a - w) (Nat.le_trans (List.length_filter_le _ _) hlen')
          (List.Pairwise.filter _ ht) ?_ ?_ (hordered left)
        · intro i hi
          exact hstart i (List.mem_cons_of_mem a (List.mem_filter.mp hi).1)
        · intro i hi
          have hi' : start i + d i ≤ start a := of_decide_eq_true (List.mem_filter.mp hi).2
          omega
      have hright : ((t.filter right).map d).sum ≤ w + B - (start a + d a) := by
        refine ih _ (start a + d a) (w + B - (start a + d a))
          (Nat.le_trans (List.length_filter_le _ _) hlen') (List.Pairwise.filter _ ht)
          ?_ ?_ (hordered right)
        · intro i hi
          exact of_decide_eq_true (List.mem_filter.mp hi).2
        · intro i hi
          have hi' := hend i (List.mem_cons_of_mem a (List.mem_filter.mp hi).1)
          omega
      have hsplit := sum_map_filter_le d left right t (fun i hi => by
        have hne : a ≠ i := fun h => ha (h ▸ hi)
        rcases hdisj a i (by simp) (List.mem_cons_of_mem a hi) hne with h | h
        · exact Or.inr (decide_eq_true h)
        · exact Or.inl (decide_eq_true h))
      simp only [List.map_cons, List.sum_cons]
      omega

/-- A feasible schedule of total work `2 * B` assigns exactly `B` to each machine. -/
theorem partition_of_feasible (jobs : List Nat) (B : Nat) (hB : jobs.sum = 2 * B)
    (s : Schedule) (hs : Feasible jobs B s) :
    machineLoad jobs s.machine false = B ∧ machineLoad jobs s.machine true = B := by
  have bound (m : Bool) : machineLoad jobs s.machine m ≤ B := by
    let indices := (List.range jobs.length).filter (fun i => s.machine i == m)
    have index_lt (i : Nat) (hi : i ∈ indices) : i < jobs.length :=
      List.mem_range.mp (List.mem_filter.mp hi).1
    have assigned (i : Nat) (hi : i ∈ indices) : s.machine i = m :=
      beq_iff_eq.mp (List.mem_filter.mp hi).2
    have hlen := List.length_filter_le (fun i => s.machine i == m) (List.range jobs.length)
    rw [List.length_range] at hlen
    refine load_le s.startC (duration jobs) jobs.length indices 2 B
      hlen (List.Pairwise.filter _ List.nodup_range) ?_ ?_ ?_
    · intro i hi
      have h := (hs.1 i (index_lt i hi)).1
      omega
    · intro i hi
      have h := (hs.1 i (index_lt i hi)).2
      omega
    · intro i j hi hj hne
      exact hs.2 i j (index_lt i hi) (index_lt j hj) ((assigned i hi).trans (assigned j hj).symm) hne
  have htotal : machineLoad jobs s.machine false + machineLoad jobs s.machine true = 2 * B := by
    simpa [machineLoad, hB] using loadBefore_sum jobs s.machine jobs.length
  have h0 := bound false
  have h1 := bound true
  constructor <;> omega

end Qatlib.Concepts.HybridSchedule.TwoMachine
