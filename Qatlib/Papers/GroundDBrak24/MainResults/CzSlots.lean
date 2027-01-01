/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.DiagonalIsing
import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.ElementaryCommutation

/-!
# Controlled-Z time slots with disjoint physical supports

The CZ count divided by the number of sites and the number of parallel
CZ slots are distinct quantities. A schedule here preserves the full
instruction multiset and its matrix. Within a slot all gates have disjoint
supports, including any single-site gates. Slots containing only local
gates have zero weight in the CZ depth.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.CzSlots

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MbqcFlow.FlowDecision (networkCzGateB)
open Qatlib.Concepts.CircuitImpl.MultiControl (source_wireGate_commute)
open SegmentProgram BondCZ

variable {n : ℕ}

/-- Physical wires touched by one instruction. -/
def wires : Instruction n → Finset (Fin n)
  | .localGate a _ => {a}
  | .controlledZ a b => {a,b}

/-- Instructions in a slot must use disjoint sets of wires. -/
def Parallel (gs : List (Instruction n)) : Prop :=
  gs.Pairwise fun g h => Disjoint (wires g) (wires h)

/-- Number of time slots containing at least one controlled-Z gate. -/
def depth (ss : List (List (Instruction n))) : ℕ :=
  ss.countP fun gs => decide (0 < czCount gs)

/-- A schedule of the same gates, without deletions, insertions or fusion. -/
structure Schedules (ss : List (List (Instruction n))) (gs : List (Instruction n)) : Prop where
  /-- The original gate list is legal. -/
  legal : ∀ g ∈ gs, Legal g
  /-- All slots are free of wire conflicts. -/
  parallel : ∀ s ∈ ss, Parallel s
  /-- Every original gate occurrence is scheduled once. -/
  perm : ss.flatten.Perm gs
  /-- The schedule realizes the specified circuit on every register state. -/
  action : program ss.flatten = program gs

/-- Counting all entanglers is additive under concatenation. -/
theorem count_append (xs ys : List (Instruction n)) :
    czCount (xs ++ ys) = czCount xs + czCount ys := by
  induction xs with
  | nil => simp [czCount]
  | cons x xs ih =>
    cases x <;> simp [czCount, ih]
    omega

/-- A permutation preserves the number of CZ occurrences. -/
theorem count_perm {xs ys : List (Instruction n)} (h : xs.Perm ys) :
    czCount xs = czCount ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => cases x <;> simp [czCount, ih]
  | swap x y => cases x <;> cases y <;> rfl
  | trans _ _ hi hj => exact hi.trans hj

private def used : List (Instruction n) → Finset (Fin n)
  | [] => ∅
  | g :: gs => wires g ∪ used gs

private theorem mem_used (gs : List (Instruction n)) (i : Fin n) :
    i ∈ used gs ↔ ∃ g ∈ gs, i ∈ wires g := by
  induction gs with
  | nil => simp [used]
  | cons g gs ih => simp [used, ih]

private theorem endpoints (gs : List (Instruction n)) (hp : Parallel gs)
    (hl : ∀ g ∈ gs, Legal g) : 2 * czCount gs ≤ (used gs).card := by
  induction gs with
  | nil => simp [czCount]
  | cons g gs ih =>
    obtain ⟨hg,hs⟩ := List.pairwise_cons.mp hp
    have hi := ih hs (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hd : Disjoint (wires g) (used gs) := by
      apply Finset.disjoint_left.mpr
      intro i hig his
      obtain ⟨x,hx,hix⟩ := (mem_used gs i).mp his
      exact Finset.disjoint_left.mp (hg x hx) hig hix
    rw [used, Finset.card_union_of_disjoint hd]
    cases g with
    | localGate a A => rw [czCount]; omega
    | controlledZ a b =>
      have hab : a ≠ b := hl _ List.mem_cons_self
      rw [czCount, wires, Finset.card_pair hab]
      omega

/-- No parallel slot can contain more than `⌊n/2⌋` legal CZs. -/
theorem slot_capacity (gs : List (Instruction n)) (hp : Parallel gs)
    (hl : ∀ g ∈ gs, Legal g) : czCount gs ≤ n / 2 := by
  have h := (endpoints gs hp hl).trans (Finset.card_le_univ _)
  rw [Fintype.card_fin] at h
  omega

private theorem capacity (ss : List (List (Instruction n)))
    (hp : ∀ s ∈ ss, Parallel s) (hl : ∀ g ∈ ss.flatten, Legal g) :
    czCount ss.flatten ≤ depth ss * (n/2) := by
  induction ss with
  | nil => simp [depth, czCount]
  | cons s ss ih =>
    rw [List.flatten_cons, List.forall_mem_append] at hl
    rw [List.forall_mem_cons] at hp
    have hi := ih hp.2 hl.2
    have hs := slot_capacity s hp.1 hl.1
    rw [List.flatten_cons, count_append, depth, List.countP_cons]
    unfold depth at hi
    by_cases hz : 0 < czCount s
    · simp only [hz, decide_true, ite_true, Nat.succ_mul]
      omega
    · simp only [hz, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero]
      omega

/-- The total number of scheduled CZ gates is at most the number of CZ
slots times the capacity of one slot. -/
theorem Schedules.capacity_bound {ss : List (List (Instruction n))} {gs : List (Instruction n)}
    (h : Schedules ss gs) : czCount gs ≤ depth ss * (n/2) := by
  rw [← count_perm h.perm]
  exact capacity ss h.parallel (fun g hg => h.legal g (h.perm.mem_iff.mp hg))

/-- The literal Eq. (59) circuit has `2n` CZs. Any schedule of those very
gates therefore needs at least four CZ slots. This does not bound other
circuits for the same unitary. -/
theorem ring_min_depth (hn : 2 ≤ n) (B J : Fin n → ℝ) (t : ℝ)
    (ss : List (List (Instruction n)))
    (h : Schedules ss (translate (DiagonalIsing.isingWord (BondEdges.ringEdge hn) B J t))) :
    4 ≤ depth ss := by
  have hc := h.capacity_bound
  rw [(DiagonalIsing.ring_ising_cz hn B J t).1] at hc
  by_contra! hlt
  have hd := Nat.mul_le_mul_right (n/2) (show depth ss ≤ 3 by omega)
  omega

/-- The enacted operator of an isolated instruction. -/
def atom : Instruction n → RegOp n
  | .localGate a U => wireGate n a U
  | .controlledZ a b => networkCzGateB a b

/-- The head instruction of a nonempty chronological list acts first. -/
theorem program_cons (x : Instruction n) (xs : List (Instruction n)) :
    program (x :: xs) = program xs * atom x := by cases x <;> rfl

/-- Concatenate controlled-Z gate lists in chronological order. -/
theorem program_append (xs ys : List (Instruction n)) :
    program (xs ++ ys) = program ys * program xs := by
  induction xs with
  | nil => simp [program]
  | cons x xs ih => rw [List.cons_append, program_cons, program_cons, ih, mul_assoc]

/-- Translating two consecutive CNOT programs preserves their order. -/
theorem translate_append (xs ys : List (ReflectionGate n)) :
    translate (xs ++ ys) = translate xs ++ translate ys := by
  induction xs with
  | nil => rfl
  | cons g xs ih => rcases g with ⟨a,U⟩ | ⟨a,b⟩ <;> simp [translate, ih]

private theorem local_cz {i a b : Fin n} (U : BondMatrices.Qubit) (hia : i ≠ a) (hib : i ≠ b) :
    Commute (wireGate n i U) (networkCzGateB a b) := by
  rw [Commute, SemiconjBy]
  ext x y
  rw [networkCzGateB, Matrix.mul_diagonal, Matrix.diagonal_mul, wireGate_apply]
  split
  · next h => rw [h a hia.symm, h b hib.symm, mul_comm]
  · simp

/-- The native matrices of disjoint instructions commute. -/
theorem atom_commute {g h : Instruction n} (hd : Disjoint (wires g) (wires h)) :
    Commute (atom g) (atom h) := by
  cases g <;> cases h
  · exact source_wireGate_commute _ _ (by simpa [wires] using hd) _ _
  · simp [wires] at hd
    exact local_cz _ hd.1 hd.2
  · have hl := hd.symm
    simp [wires] at hl
    exact (local_cz _ hl.1 hl.2).symm
  · rw [Commute, SemiconjBy]
    simp only [atom, networkCzGateB, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _

/-- Two subprograms can be exchanged if every cross pair of instructions
uses disjoint supports. -/
theorem program_commute (xs ys : List (Instruction n))
    (hd : ∀ x ∈ xs, ∀ y ∈ ys, Disjoint (wires x) (wires y)) :
    Commute (program xs) (program ys) := by
  induction xs with
  | nil => exact Commute.one_left _
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hd
    rw [program_cons]
    refine (ih hd.2).mul_left ?_
    have hx := hd.1
    clear ih hd
    induction ys with
    | nil => exact Commute.one_right _
    | cons y ys ih =>
      rw [List.forall_mem_cons] at hx
      rw [program_cons]
      exact (ih hx.2).mul_right (atom_commute hx.1)

/-- Concatenating two schedules preserves their legal disjoint execution. -/
theorem Schedules.append {ss tt : List (List (Instruction n))} {xs ys : List (Instruction n)}
    (hs : Schedules ss xs) (ht : Schedules tt ys) : Schedules (ss ++ tt) (xs ++ ys) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact List.forall_mem_append.mpr ⟨hs.legal,ht.legal⟩
  · exact List.forall_mem_append.mpr ⟨hs.parallel,ht.parallel⟩
  · rw [List.flatten_append]
    exact hs.perm.append ht.perm
  · rw [List.flatten_append, program_append, hs.action, ht.action, program_append]

/-- CZ-slot counts add under concatenation. -/
theorem depth_append (ss tt : List (List (Instruction n))) :
    depth (ss ++ tt) = depth ss + depth tt :=
  List.countP_append

end Qatlib.Papers.GroundDBrak24.MainResults.CzSlots
