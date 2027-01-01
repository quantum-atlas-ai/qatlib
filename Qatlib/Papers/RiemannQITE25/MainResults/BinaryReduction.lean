/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.Conjunction

@[expose] public section

/-!
# Binary trees of conjunction flags

In the construction of arXiv:2504.01065v1, Section 3.1, a pair of
controls can be replaced by its AND on a fresh work wire. The order
of the disjoint joins in each level and the treatment of an odd
remaining control can vary. Here a schedule can reorder the active
wires between any two joins. Every schedule reducing to a single wire
has the same number of binary operations. A queue gives an explicit
choice for every positive input size.
-/

set_option autoImplicit false

namespace Qatlib.Papers.RiemannQITE25.MainResults.BinaryReduction

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

variable {N : ℕ}

/-- One pair of active controls and a fresh target to hold their conjunction. -/
structure Merge (N : ℕ) where
  /-- First active control. -/
  left : Fin N
  /-- Second active control. -/
  right : Fin N
  /-- New output flag. -/
  target : Fin N

/-- Physical wires of a single operation are pairwise distinct. -/
def Distinct (j : Merge N) : Prop :=
  j.left ≠ j.right ∧ j.left ≠ j.target ∧ j.right ≠ j.target

/-- A fresh flag replaces two controls. The target occurs neither among
the retained controls nor among future targets. Arbitrary reorderings
of the active list do not charge a physical swap. -/
inductive Reduces : List (Fin N) → List (Merge N) → Fin N → Prop
  | done (r : Fin N) : Reduces [r] [] r
  | step {active rest next : List (Fin N)} {j : Merge N} {js : List (Merge N)} {r : Fin N}
      (pick : active.Perm (j.left :: j.right :: rest)) (legal : Distinct j)
      (fresh : j.target ∉ rest) (once : j.target ∉ js.map Merge.target)
      (place : next.Perm (j.target :: rest)) (run : Reduces next js r) :
      Reduces active (j :: js) r

variable {active : List (Fin N)} {js : List (Merge N)} {r : Fin N}

/-- Exactly one fewer joins than inputs, including the single-input case. -/
theorem size (h : Reduces active js r) : js.length + 1 = active.length := by
  induction h with
  | done => rfl
  | step pick _ _ _ place _ ih =>
    have h₁ := pick.length_eq
    have h₂ := place.length_eq
    simp only [List.length_cons] at h₁ h₂ ⊢
    omega

/-- The three wires in every join are distinct and targets are single use. -/
theorem wires (h : Reduces active js r) :
    (∀ j ∈ js, Distinct j) ∧ (js.map Merge.target).Nodup := by
  induction h with
  | done => simp
  | step _ hj _ hu _ _ ih =>
    rw [List.forall_mem_cons, List.map_cons, List.nodup_cons]
    exact ⟨⟨hj, ih.1⟩, hu, ih.2⟩

/-- Basis action of the Boolean part of a schedule. -/
def run : List (Merge N) → Reg N → Reg N
  | [], x => x
  | j :: tail, x => run tail (Function.update x j.target (x j.left && x j.right))

private theorem perm_all {α : Type} {l k : List α} (p : l.Perm k) (P : α → Prop) :
    (∀ i ∈ l, P i) ↔ ∀ i ∈ k, P i :=
  ⟨fun h i hi => h i (p.mem_iff.mpr hi), fun h i hi => h i (p.mem_iff.mp hi)⟩

/-- The final wire tests every input, for any order of the binary joins. -/
theorem predicate (h : Reduces active js r) (x : Reg N) :
    run js x r = true ↔ ∀ i ∈ active, x i = true := by
  induction h generalizing x with
  | done => simp [run]
  | @step active rest next j js r pick _ fresh _ place _ ih =>
    rw [run, ih, perm_all place, perm_all pick, List.forall_mem_cons,
      List.forall_mem_cons, List.forall_mem_cons, Function.update_self, Bool.and_eq_true]
    have he (i : Fin N) (hi : i ∈ rest) :
        Function.update x j.target (x j.left && x j.right) i = x i :=
      Function.update_of_ne (show i ≠ j.target from fun e => fresh (e ▸ hi)) _ _
    rw [and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun i => forall_congr' fun hi => by rw [he i hi]

/-- Take two controls from the front and put their new flag at the back.
A carried unpaired control is then available to the next level. -/
def queue : List (Fin N) → List (Fin N) → List (Merge N)
  | a :: b :: tail, t :: spare =>
      ⟨a,b,t⟩ :: queue (tail ++ [t]) spare
  | _, [] => []
  | [], _ :: _ => []
  | [_], _ :: _ => []
termination_by _ spare => spare.length

/-- The queue exhausts exactly the supplied fresh wires. -/
theorem queue_spec (xs free : List (Fin N)) (h : (xs ++ free).Nodup)
    (hl : free.length + 1 = xs.length) :
    (queue xs free).map Merge.target = free ∧ ∃ out, Reduces xs (queue xs free) out := by
  induction free generalizing xs with
  | nil =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl.symm
    exact ⟨by rw [queue]; rfl, a, by rw [queue]; exact .done _⟩
  | cons t free ih =>
    match xs with
    | [] => simp at hl
    | [a] => simp at hl
    | a :: b :: tail =>
      simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append,
        not_or] at h
      have hw : ((tail ++ [t]) ++ free).Nodup := by
        simpa only [List.append_assoc, List.singleton_append] using h.2.2
      have he : free.length + 1 = (tail ++ [t]).length := by
        simp only [List.length_cons, List.length_append, List.length_nil] at hl ⊢
        omega
      obtain ⟨ht,out,hr⟩ := ih _ hw he
      obtain ⟨htail,_⟩ := List.nodup_cons.mp
        ((List.perm_middle (a := t) (l₁ := tail) (l₂ := free)).nodup_iff.mp h.2.2)
      rw [queue, List.map_cons, ht]
      refine ⟨rfl, out, .step (List.Perm.refl _) ?_ ?_ ?_ ?_ hr⟩
      · exact ⟨h.1.1, h.1.2.2.1, h.2.1.2.1⟩
      · exact fun ht' => htail (List.mem_append_left _ ht')
      · rw [ht]
        exact fun ht' => htail (List.mem_append_right _ ht')
      · simp

/-- The wires of the data register in physical order. -/
def data (n : ℕ) := List.ofFn (reflectionDataWire n)

/-- The scratch register supplies the targets of the joins. -/
def work (n : ℕ) := List.ofFn (reflectionWorkWire n)

/-- A schedule on every input bit with targets taken only from the
clean work register. No number of joins is assumed. -/
structure Schedule (n : ℕ) where
  /-- Forward execution order of the binary operations. -/
  ops : List (Merge (n + (n - 1)))
  /-- Sole surviving control after the reduction. -/
  root : Fin (n + (n - 1))
  /-- Each step consumes two active wires and returns one fresh flag. -/
  reduces : Reduces (data n) ops root
  /-- Every join writes to a clean work wire of the extended register. -/
  workspace : ∀ j ∈ ops, j.target ∈ work n

/-- There is a legal queue realization on all positive input sizes. -/
theorem queue_schedule (n : ℕ) (hn : 1 ≤ n) :
    ∃ s : Schedule n, s.ops = queue (data n) (work n) := by
  have hd : (data n ++ work n).Nodup := by
    rw [List.nodup_append, data, work, List.nodup_ofFn, List.nodup_ofFn]
    refine ⟨?_, ?_, ?_⟩
    · intro i j e
      exact Fin.ext (by simpa [reflectionDataWire] using congrArg Fin.val e)
    · intro i j e
      exact Fin.ext (by simpa [reflectionWorkWire] using congrArg Fin.val e)
    · intro a ha b hb e
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
      have hv := congrArg Fin.val e
      simp only [reflectionDataWire, reflectionWorkWire, Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
  have hl : (work n).length + 1 = (data n).length := by
    simp only [work, data, List.length_ofFn]
    omega
  obtain ⟨he, r, hr⟩ := queue_spec _ _ hd hl
  refine ⟨⟨_, r, hr, ?_⟩, rfl⟩
  intro j hj
  have ht := List.mem_map_of_mem (f := Merge.target) hj
  rwa [he] at ht

/-- The number of flags depends only on the number of input wires. -/
theorem merge_count {n : ℕ} (s : Schedule n) : s.ops.length = n - 1 := by
  have h := size s.reduces
  rw [data, List.length_ofFn] at h
  omega

end Qatlib.Papers.RiemannQITE25.MainResults.BinaryReduction
