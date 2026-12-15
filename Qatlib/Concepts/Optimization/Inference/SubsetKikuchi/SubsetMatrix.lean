/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset

/-!
# Kikuchi matrices on fixed-size subsets

[KothariXu2025Smooth], Definitions 2.1–2.2 and Claim 4.4. The parity
lemma records the effect of the literal odd-order cutoff in the locked version.
-/

@[expose] public section

namespace Qatlib.Concepts.SubsetKikuchi.SubsetMatrix

/-- Subsets of a finite ground set at a fixed hierarchy level. -/
abbrev Level (n level : Nat) := {s : Finset (Fin n) // s.card = level}

/-- The two disjoint sides of the symmetric difference. -/
def delta {n : Nat} (s t : Finset (Fin n)) : Finset (Fin n) := (s \ t) ∪ (t \ s)

/-- The intersection cancels equally from the row and column cardinalities. -/
theorem delta_card_even {n level : Nat} (s t : Level n level) :
    Even (delta s.val t.val).card := by
  have disjointSides : Disjoint (s.val \ t.val) (t.val \ s.val) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have sizes : (s.val \ t.val).card = (t.val \ s.val).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr (s.property.trans t.property.symm)
  exact ⟨(t.val \ s.val).card, by rw [delta, Finset.card_union_of_disjoint disjointSides, sizes]⟩

/-- Even-order entry of Definition 2.1. -/
def entry {n r level : Nat} (g : Level n r → ℝ) (s t : Level n level) : ℝ :=
  if h : (delta s.val t.val).card = r then g ⟨delta s.val t.val, h⟩ else 0

/-- Entry with the literal cutoff in Definition 2.2, for any contraction formula. -/
def oddPrintedEntry {n level : Nat} (r : Nat) (contract : Level n level → Level n level → ℝ)
    (s t : Level n level) : ℝ :=
  if (delta s.val t.val).card = 2 * r - 1 then contract s t else 0

/-- The odd cutoff in the locked text forces every entry to vanish. -/
theorem oddPrintedEntry_zero {n level r : Nat} (rpos : 0 < r)
    (contract : Level n level → Level n level → ℝ) (s t : Level n level) :
    oddPrintedEntry r contract s t = 0 := by
  obtain ⟨half, hhalf⟩ := delta_card_even s t
  have impossible : (delta s.val t.val).card ≠ 2 * r - 1 := by omega
  simp [oddPrintedEntry, impossible]

/-- Number of candidate neighbors obtained by removing and inserting half an edge. -/
def regularDegree (n level r : Nat) : Nat :=
  (n - level).choose (r / 2) * level.choose (r / 2)

/-- Coordinate of the lifted planted vector on a subset. -/
def liftSign {n : Nat} (v : Fin n → ℝ) (s : Finset (Fin n)) : ℝ := ∏ i ∈ s, v i

/-- A Boolean spike has a lifted coefficient of square one in every subset. -/
theorem liftSign_square {n : Nat} (v : Fin n → ℝ) (hv : ∀ i, v i * v i = 1)
    (s : Finset (Fin n)) : liftSign v s * liftSign v s = 1 := by
  unfold liftSign
  rw [← Finset.prod_mul_distrib]
  simp [hv]

/-- On a supported even-order entry, the lifted sign factors cancel all shared indices. -/
theorem liftSign_delta {n : Nat} (v : Fin n → ℝ) (hv : ∀ i, v i * v i = 1)
    (s t : Finset (Fin n)) : liftSign v (delta s t) = liftSign v s * liftSign v t := by
  have sides : Disjoint (s \ t) (t \ s) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have sSplit : liftSign v s = liftSign v (s \ t) * liftSign v (s ∩ t) := by
    unfold liftSign
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter s t),
      Finset.sdiff_union_inter]
  have tSplit : liftSign v t = liftSign v (t \ s) * liftSign v (s ∩ t) := by
    rw [Finset.inter_comm s t]
    unfold liftSign
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter t s),
      Finset.sdiff_union_inter]
  calc
    liftSign v (delta s t) = liftSign v (s \ t) * liftSign v (t \ s) :=
      Finset.prod_union sides
    _ = (liftSign v (s \ t) * liftSign v (s ∩ t)) *
        (liftSign v (t \ s) * liftSign v (s ∩ t)) := by
      rw [mul_mul_mul_comm, liftSign_square v hv, mul_one]
    _ = liftSign v s * liftSign v t := by rw [← sSplit, ← tSplit]

end Qatlib.Concepts.SubsetKikuchi.SubsetMatrix
