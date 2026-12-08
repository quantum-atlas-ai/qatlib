/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnitaryDigraph.MainResults.LineUnitary
public import Qatlib.Papers.UnitaryDigraph.MainResults.Permutation
public import Qatlib.Papers.UnitaryDigraph.MainResults.Quadrangular
public import Mathlib.Data.Fintype.Powerset

/-!
# Finite patterns in the remarks on unitary digraphs

These examples check the patterns and degree conventions of [Severini2003],
Remarks 1–5 and 7. The last example checks the matrix-pattern claim used in the
printed proof of Proposition 1 on the three-vertex bidirected path.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs.Digraph
open Qatlib.Papers.UnitaryDigraph.MainResults.Permutation
open Qatlib.Papers.UnitaryDigraph.MainResults.Quadrangular
open Qatlib.Papers.UnitaryDigraph.MainResults.LineUnitary

namespace Qatlib.Papers.UnitaryDigraph.MainResults.SourceExamples

/-- Count a finite set by filtering its explicitly decidable predicate. -/
private theorem filter_ncard {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    ({x | p x} : Set A).ncard = (Finset.univ.filter p).card := by
  have h : (↑(Finset.univ.filter p) : Set A) = {x | p x} := by
    ext x
    simp
  rw [← h, Set.ncard_coe_finset]

/-- The outgoing-neighbor count agrees with the finite adjacency test. -/
private theorem out_ncard {A : Type} [Fintype A] (D : Digraph A) [DecidableRel D.Adj] (i : A) :
    (D.outNbrs i).ncard = (Finset.univ.filter (D.Adj i)).card := by
  rw [outNbrs_eq, filter_ncard]

/-- The incoming-neighbor count agrees with the finite adjacency test. -/
private theorem in_ncard {A : Type} [Fintype A] (D : Digraph A) [DecidableRel D.Adj] (i : A) :
    (D.inNbrs i).ncard = (Finset.univ.filter (fun j => D.Adj j i)).card := by
  rw [inNbrs_eq, filter_ncard]

/-- Count common successors by filtering the conjunction of the two adjacency tests. -/
private theorem common_out_ncard {A : Type} [Fintype A] (D : Digraph A) [DecidableRel D.Adj]
    (i j : A) :
    (D.outNbrs i ∩ D.outNbrs j).ncard =
      (Finset.univ.filter (fun k => D.Adj i k ∧ D.Adj j k)).card := by
  have h : D.outNbrs i ∩ D.outNbrs j = {k | D.Adj i k ∧ D.Adj j k} := by
    ext k
    simp
  rw [h, filter_ncard]

/-- Count common predecessors by filtering the conjunction of the two adjacency tests. -/
private theorem common_in_ncard {A : Type} [Fintype A] (D : Digraph A) [DecidableRel D.Adj]
    (i j : A) :
    (D.inNbrs i ∩ D.inNbrs j).ncard =
      (Finset.univ.filter (fun k => D.Adj k i ∧ D.Adj k j)).card := by
  have h : D.inNbrs i ∩ D.inNbrs j = {k | D.Adj k i ∧ D.Adj k j} := by
    ext k
    simp
  rw [h, filter_ncard]

/-- The two directional strong quadrangularity conditions imply quadrangularity, as
in [Severini2003], Remark 1. -/
theorem quadrangular_of_directional_strong {V : Type} (D : Digraph V)
    (hout : OutStronglyQuadrangular D) (hin : InStronglyQuadrangular D) :
    Quadrangular D := by
  have hrev : OutStronglyQuadrangular (reverse D) := by
    simpa only [OutStronglyQuadrangular, InStronglyQuadrangular, reverse_outNbrs,
      reverse_outNbrsOthers] using hin
  intro i j hij
  exact ⟨outQuadrangular_of_outSQ D hout i j hij, by
    simpa only [reverse_outNbrs] using outQuadrangular_of_outSQ (reverse D) hrev i j hij⟩

/-- The pattern with rows `100`, `100`, and `011` separates the simultaneous and
directional definitions of strong quadrangularity. -/
def simultaneousPattern : Digraph (Fin 3) :=
  ⟨fun i j => (i.val < 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val ≠ 0)⟩

private instance : DecidableRel simultaneousPattern.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val < 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val ≠ 0)))

/-- Each nonempty set fails to have shared neighbors on at least one side. -/
private theorem no_simultaneous_overlap : ∀ s : Finset (Fin 3), s.Nonempty →
    (∀ i ∈ s, ∃ j ∈ s, j ≠ i ∧ ∃ c, simultaneousPattern.Adj i c ∧ simultaneousPattern.Adj j c) →
    ¬ (∀ i ∈ s, ∃ j ∈ s, j ≠ i ∧ ∃ c, simultaneousPattern.Adj c i ∧ simultaneousPattern.Adj c j) := by
  decide

/-- Under the definition requiring the same witness set on both sides, strong
quadrangularity does not force quadrangularity, even with all rows and columns nonempty. -/
theorem simultaneous_strong_counterexample :
    StronglyQuadrangular simultaneousPattern ∧ ¬ Quadrangular simultaneousPattern ∧
      (∀ i, (simultaneousPattern.inNbrs i).Nonempty ∧ (simultaneousPattern.outNbrs i).Nonempty) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨S, T, _, hsmall, _, hout, _, hin, _⟩
    let s := S.toFinite.toFinset
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := (Set.ncard_pos S.toFinite).mp ((Nat.zero_le T.ncard).trans_lt hsmall)
      exact ⟨i, S.toFinite.mem_toFinset.mpr hi⟩
    apply no_simultaneous_overlap s hs
    · intro i hi
      obtain ⟨c, hc, hc'⟩ := hout i (S.toFinite.mem_toFinset.mp hi)
      simp only [outNbrsOthers, Set.mem_iUnion, exists_prop] at hc'
      obtain ⟨j, hj, hji, hclose⟩ := hc'
      exact ⟨j, S.toFinite.mem_toFinset.mpr hj, hji, c, mem_outNbrs.mp hc, mem_outNbrs.mp hclose⟩
    · intro i hi
      obtain ⟨c, hc, hc'⟩ := hin i (S.toFinite.mem_toFinset.mp hi)
      simp only [inNbrsOthers, Set.mem_iUnion, exists_prop] at hc'
      obtain ⟨j, hj, hji, hclose⟩ := hc'
      exact ⟨j, S.toFinite.mem_toFinset.mpr hj, hji, c, mem_inNbrs.mp hc, mem_inNbrs.mp hclose⟩
  · intro h
    apply (h 0 1 (by decide)).1
    rw [common_out_ncard]
    decide
  · intro i
    have hw : ∀ v : Fin 3,
        (∃ a, simultaneousPattern.Adj a v) ∧ (∃ b, simultaneousPattern.Adj v b) := by decide
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hw i
    exact ⟨⟨a, mem_inNbrs.mpr ha⟩, ⟨b, mem_outNbrs.mpr hb⟩⟩

/-- The loopless triangle printed in [Severini2003], Remark 2. -/
def trianglePattern : Digraph (Fin 3) := ⟨fun i j => i ≠ j⟩

private instance : DecidableRel trianglePattern.Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j))

/-- The printed triangle has incoming and outgoing valency two at every vertex. -/
theorem triangle_two_regular :
    ∀ i, (trianglePattern.inNbrs i).ncard = 2 ∧ (trianglePattern.outNbrs i).ncard = 2 := by
  have h : ∀ i : Fin 3,
      (Finset.univ.filter (fun j => trianglePattern.Adj j i)).card = 2 ∧
      (Finset.univ.filter (trianglePattern.Adj i)).card = 2 := by decide
  intro i
  rw [in_ncard, out_ncard]
  exact h i

/-- The first two triangle vertices have a unique common successor. -/
theorem triangle_not_out_quadrangular : ¬ OutQuadrangular trianglePattern := by
  intro h
  apply h 0 1 (by decide)
  rw [common_out_ncard]
  decide

/-- The two-regular triangle is neither quadrangular nor a unitary support. -/
theorem triangle_not_quadrangular_or_unitary :
    ¬ Quadrangular trianglePattern ∧ ¬ IsUnitaryDigraph trianglePattern :=
  ⟨fun h => triangle_not_out_quadrangular (fun i j hne => (h i j hne).1),
    fun h => triangle_not_out_quadrangular (outQuadrangular_of_isUnitaryDigraph _ h)⟩

/-- The four-by-four pattern with full top rows and two nonzero entries in each
bottom row, as printed in [Severini2003], Remark 3. -/
def fourByFourPattern : Digraph (Fin 4) := ⟨fun i j => i.val < 2 ∨ j.val < 2⟩

private instance : DecidableRel fourByFourPattern.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val < 2 ∨ j.val < 2))

/-- All common-neighbor counts of distinct vertices of the printed pattern avoid one. -/
theorem four_by_four_quadrangular : Quadrangular fourByFourPattern := by
  have h : ∀ i j : Fin 4, i ≠ j →
      (Finset.univ.filter (fun k => fourByFourPattern.Adj i k ∧ fourByFourPattern.Adj j k)).card ≠ 1 ∧
      (Finset.univ.filter (fun k => fourByFourPattern.Adj k i ∧ fourByFourPattern.Adj k j)).card ≠ 1 :=
    by decide
  intro i j hij
  rw [common_out_ncard, common_in_ncard]
  exact h i j hij

/-- Three rows share neighbors only in the first two columns. -/
private def fourRows : Finset (Fin 4) := {0, 2, 3}

/-- The first two columns contain all pairwise overlaps of the selected rows. -/
private def fourCols : Finset (Fin 4) := {0, 1}

/-- Among the three selected indices, each row shares column zero with another. -/
private theorem four_rows_share : ∀ i : Fin 4, i ∈ fourRows →
    ∃ j ∈ fourRows, j ≠ i ∧ fourByFourPattern.Adj i 0 ∧ fourByFourPattern.Adj j 0 := by
  decide

/-- The three selected rows have no pairwise overlap outside the first two columns. -/
private theorem four_overlap_sub : ∀ i j c : Fin 4, i ∈ fourRows → j ∈ fourRows → i ≠ j →
    fourByFourPattern.Adj i c → fourByFourPattern.Adj j c → c ∈ fourCols := by
  decide

/-- The printed pattern is symmetric. -/
private theorem four_symm {i j : Fin 4} (h : fourByFourPattern.Adj i j) :
    fourByFourPattern.Adj j i := by
  exact Or.symm h

/-- The same three indices on both sides witness failure of strong quadrangularity. -/
theorem four_by_four_not_strongly_quadrangular : ¬ StronglyQuadrangular fourByFourPattern := by
  intro h
  have hsmall : (↑fourCols : Set (Fin 4)).ncard < (↑fourRows : Set (Fin 4)).ncard := by
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    decide
  apply h
  refine ⟨fourRows, fourCols, fourCols, hsmall, hsmall, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, hji, hi0, hj0⟩ := four_rows_share i hi
    exact ⟨0, mem_outNbrs.mpr hi0, mem_outNbrsOthers hj hji (mem_outNbrs.mpr hj0)⟩
  · intro i hi j hj hij c hc
    exact four_overlap_sub i j c hi hj hij (mem_outNbrs.mp hc.1) (mem_outNbrs.mp hc.2)
  · intro i hi
    obtain ⟨j, hj, hji, hi0, hj0⟩ := four_rows_share i hi
    exact ⟨0, mem_inNbrs.mpr (four_symm hi0), mem_inNbrsOthers hj hji (mem_inNbrs.mpr (four_symm hj0))⟩
  · intro i hi j hj hij c hc
    exact four_overlap_sub i j c hi hj hij (four_symm (mem_inNbrs.mp hc.1))
      (four_symm (mem_inNbrs.mp hc.2))

/-- The quadrangular pattern of Remark 3 does not support a unitary. -/
theorem four_by_four_not_unitary : ¬ IsUnitaryDigraph fourByFourPattern :=
  fun h => four_by_four_not_strongly_quadrangular (lemma1 _ h)

/-- The sources in the printed line labeling `(0,1), (0,0), (1,0)`. -/
def printedRootSource (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0

/-- The targets in the printed line labeling `(0,1), (0,0), (1,0)`. -/
def printedRootTarget (i : Fin 3) : Fin 2 := if i = 0 then 1 else 0

/-- The root of Remark 4 has precisely the three nonzero entries of its printed matrix. -/
theorem printed_root_pattern : ∀ u v : Fin 2,
    (∃ i : Fin 3, printedRootSource i = u ∧ printedRootTarget i = v) ↔ u = 0 ∨ v = 0 := by
  decide

/-- The induced line digraph has the entries of the source's printed three-by-three matrix. -/
theorem printed_line_pattern : ∀ i j : Fin 3,
    (lineOfArcs printedRootSource printedRootTarget).Adj i j ↔
      (i = 0 ∧ j = 2) ∨ (i ≠ 0 ∧ j ≠ 2) := by
  change ∀ i j : Fin 3, printedRootTarget i = printedRootSource j ↔
    (i = 0 ∧ j = 2) ∨ (i ≠ 0 ∧ j ≠ 2)
  decide

/-- The line vertex `(0,1)` has two predecessors and only one successor. -/
theorem printed_line_degree_gap :
    ((lineOfArcs printedRootSource printedRootTarget).inNbrs 0).ncard = 2 ∧
      ((lineOfArcs printedRootSource printedRootTarget).outNbrs 0).ncard = 1 := by
  rw [line_of_arcs_in_nbrs, line_of_arcs_out_nbrs, filter_ncard, filter_ncard]
  decide

/-- The root has a reversing arc permutation, so its line is unitary despite the
line vertex's degree imbalance. This proves the concrete claim of Remark 4. -/
theorem printed_line_unitary_not_eulerian :
    IsUnitaryDigraph (lineOfArcs printedRootSource printedRootTarget) ∧
      ¬ Eulerian (lineOfArcs printedRootSource printedRootTarget) := by
  constructor
  · apply isUnitaryDigraph_lineOfArcs_of_arc_degree_balance
    intro v
    have h : ∀ i : Fin 3, printedRootSource (Equiv.swap (0 : Fin 3) 2 i) = printedRootTarget i :=
      by decide
    apply Nat.card_congr ((Equiv.swap (0 : Fin 3) 2).subtypeEquiv ?_)
    intro i
    change printedRootTarget i = v ↔ printedRootSource (Equiv.swap (0 : Fin 3) 2 i) = v
    rw [h]
  · intro h
    have h0 := h (0 : Fin 3)
    rw [printed_line_degree_gap.1, printed_line_degree_gap.2] at h0
    omega

/-- Enumerate the two-element subsets of five labels in lexicographic order. -/
def petersenLabel (i : Fin 10) : Finset (Fin 5) :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}] i

/-- The Petersen graph as the Kneser adjacency on two-element subsets of a five-element set. -/
def petersenPattern : Digraph (Fin 10) :=
  ⟨fun i j => Disjoint (petersenLabel i) (petersenLabel j)⟩

/-- Petersen adjacency is decided by testing disjointness of the two explicit labels. -/
instance : DecidableRel petersenPattern.Adj := fun i j =>
  inferInstanceAs (Decidable (Disjoint (petersenLabel i) (petersenLabel j)))

/-- The Kneser enumeration indexes each two-element subset once. -/
theorem petersen_label_iff (s : Finset (Fin 5)) :
    (∃! i, petersenLabel i = s) ↔ s.card = 2 := by
  have h : ∀ t : Finset (Fin 5),
      (∃ i : Fin 10, petersenLabel i = t ∧
        ∀ j : Fin 10, petersenLabel j = t → j = i) ↔ t.card = 2 := by decide
  exact h s

/-- The Petersen graph has valency three on each side. -/
theorem petersen_three_regular :
    ∀ i, (petersenPattern.inNbrs i).ncard = 3 ∧ (petersenPattern.outNbrs i).ncard = 3 := by
  have h : ∀ i : Fin 10,
      (Finset.univ.filter (fun j => petersenPattern.Adj j i)).card = 3 ∧
      (Finset.univ.filter (petersenPattern.Adj i)).card = 3 := by decide
  intro i
  rw [in_ncard, out_ncard]
  exact h i

/-- Distinct Petersen vertices have zero common neighbors if adjacent and one
otherwise, giving the parameters `(10,3,0,1)` in Remark 5. -/
theorem petersen_common_neighbors :
    ∀ i j, i ≠ j →
      (petersenPattern.outNbrs i ∩ petersenPattern.outNbrs j).ncard =
        if petersenPattern.Adj i j then 0 else 1 := by
  have h : ∀ i j : Fin 10, i ≠ j →
      (Finset.univ.filter (fun k => petersenPattern.Adj i k ∧ petersenPattern.Adj j k)).card =
        if petersenPattern.Adj i j then 0 else 1 := by decide
  intro i j hij
  rw [common_out_ncard]
  exact h i j hij

/-- The Petersen graph fails quadrangularity and therefore cannot support a unitary. -/
theorem petersen_not_quadrangular_or_unitary :
    ¬ Quadrangular petersenPattern ∧ ¬ IsUnitaryDigraph petersenPattern := by
  have h : ¬ OutQuadrangular petersenPattern := by
    intro H
    apply H 0 1 (by decide)
    rw [petersen_common_neighbors 0 1 (by decide)]
    decide
  exact ⟨fun hq => h (fun i j hne => (hq i j hne).1),
    fun hu => h (outQuadrangular_of_isUnitaryDigraph _ hu)⟩

/-- The complement replaces adjacency by nonadjacency and therefore also changes loops. -/
def complement {V : Type} (D : Digraph V) : Digraph V := ⟨fun u v => ¬ D.Adj u v⟩

/-- The diagonal support of the identity on three vertices. -/
def diagonalPattern : Digraph (Fin 3) := ⟨fun i j => i = j⟩

/-- The identity's support is unitary, although its complement is the nonunitary triangle.
This is a concrete witness for the assertion of [Severini2003], Remark 7. -/
theorem diagonal_unitary_complement_not_unitary :
    IsUnitaryDigraph diagonalPattern ∧ ¬ IsUnitaryDigraph (complement diagonalPattern) := by
  refine ⟨⟨1, Submonoid.one_mem _, ?_⟩, triangle_not_quadrangular_or_unitary.2⟩
  intro i j
  by_cases h : i = j <;> simp [diagonalPattern, Matrix.one_apply, h]

/-- If a graph is isomorphic to its complement, unitary realizability agrees on both
supports by the same permutation on the row and column vertices. -/
theorem unitary_iff_isomorphic_complement {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (h : Isomorphic D (complement D)) :
    IsUnitaryDigraph D ↔ IsUnitaryDigraph (complement D) := by
  obtain ⟨e, he⟩ := h
  exact lemma2 ⟨e, e, fun i j => (he i j).symm⟩

private instance : DecidableRel (nPath 3).Adj :=
  fun i j => inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

/-- The three-vertex path is strongly connected, so its zero-one support is irreducible
in the sense used in the printed proof of [Severini2003], Proposition 1. -/
theorem three_path_strongly_connected : StronglyConnected (nPath 3) := by
  have h : ∀ i j : Fin 3, i = j ∨ (nPath 3).Adj i j ∨
      ((nPath 3).Adj i 1 ∧ (nPath 3).Adj 1 j) := by decide
  intro i j
  rcases h i j with rfl | hstep | ⟨hleft, hright⟩
  · exact .refl
  · exact .single hstep
  · exact (Relation.ReflTransGen.single hleft).tail hright

/-- The three-vertex path has exactly four nonzero entries, which is `2 * (3 - 1)`. -/
theorem three_path_arc_count : Nat.card (Arc (nPath 3)) = 2 * (3 - 1) := by
  change ({p : Fin 3 × Fin 3 | (nPath 3).Adj p.1 p.2} : Set (Fin 3 × Fin 3)).ncard = _
  rw [filter_ncard]
  decide

/-- No permutation of the three vertices gives the off-diagonal three-cycle of
the matrix-pattern assertion quoted in the proof of Proposition 1. -/
theorem three_path_no_permuted_cycle :
    ¬ ∃ e : Equiv.Perm (Fin 3), ∀ i, (nPath 3).Adj (e i) (e (next (by decide) i)) := by
  have h : ¬ ∃ c : Fin 3 → Fin 3, (∀ i j, c i = c j → i = j) ∧
      (∀ i, (nPath 3).Adj (c i) (c (next (by decide) i))) := by decide
  rintro ⟨e, he⟩
  exact h ⟨e, fun _ _ hij => e.injective hij, he⟩

end Qatlib.Papers.UnitaryDigraph.MainResults.SourceExamples
