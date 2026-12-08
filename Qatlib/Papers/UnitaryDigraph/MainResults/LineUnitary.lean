/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnitaryDigraph.MainResults.Complete
public import Qatlib.Papers.UnitaryDigraph.MainResults.Quadrangular
public import Qatlib.Papers.UnitaryDigraph.MainResults.Specular
public import Qatlib.Papers.UnitaryDigraph.MainResults.LineRepresentation

@[expose] public section

/-!
# Unitary support of a line digraph with labeled arcs

For [Severini2003], Theorem 3, the line digraph keeps individual arcs as its
vertices, including parallel arcs. Its matrix admits a unitary realization
exactly when every vertex has the same number of entering and leaving arcs.
The rectangular block at a vertex has equal row and column counts by unitarity.
A row of degree k has exactly k minus one other rows with its neighborhood.
The reverse direction uses the existing complete-block construction.

The same model covers Corollary 1 with the standing nonempty-neighborhood
assumptions of Section 2 and Corollary 3 with generator-labeled Cayley arcs.

[Fixed arXiv version](https://arxiv.org/pdf/math/0205187v2)
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs.Digraph (mem_outNbrs)
open Qatlib.Papers.UnitaryDigraph.MainResults.Quadrangular (outNbrs_nonempty_of_isUnitaryDigraph)
open Qatlib.Papers.UnitaryDigraph.MainResults.Complete
open Qatlib.Papers.UnitaryDigraph.MainResults.Specular (theorem1)

namespace Qatlib.Papers.UnitaryDigraph.MainResults.LineUnitary

/-- The incoming and outgoing arc fibers over an endpoint have equal cardinality whenever the
line digraph has a unitary realization. Each fiber counts the arc labels individually. -/
theorem arc_degree_balance_of_unitary_lineOfArcs {V E : Type} [Fintype E] [DecidableEq E]
    (src dst : E → V) (hU : IsUnitaryDigraph (lineOfArcs src dst)) (v : V) :
    Nat.card {e : E // dst e = v} = Nat.card {e : E // src e = v} := by
  classical
  obtain ⟨U, hUnitary, hSupport⟩ := hU
  let rows := Finset.univ.filter (fun i : E => dst i = v)
  let cols := Finset.univ.filter (fun j : E => src j = v)
  have hzero (i j : E) (hij : dst i ≠ src j) : U i j = 0 := by
    by_contra hEntry
    exact hij ((hSupport i j).mp hEntry)
  have hrow (i : E) (hi : i ∈ rows) :
      ∑ j ∈ cols, U i j * star (U i j) = 1 := by
    have hi' : dst i = v := (Finset.mem_filter.mp hi).2
    have h := congrArg (fun M : Matrix E E ℂ => M i i)
      (Matrix.mem_unitaryGroup_iff.mp hUnitary)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ite_true] at h
    rw [← h]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    have hj' : src j ≠ v := fun hj' => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)
    rw [hzero i j (fun h => hj' (h.symm.trans hi')), zero_mul]
  have hcol (j : E) (hj : j ∈ cols) :
      ∑ i ∈ rows, U i j * star (U i j) = 1 := by
    have hj' : src j = v := (Finset.mem_filter.mp hj).2
    have h := congrArg (fun M : Matrix E E ℂ => M j j)
      (Matrix.mem_unitaryGroup_iff'.mp hUnitary)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ite_true] at h
    rw [← h]
    simp_rw [mul_comm (star (U _ j))]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hi' : dst i ≠ v := fun hi' => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
    rw [hzero i j (fun h => hi' (h.trans hj')), zero_mul]
  have hcard : rows.card = cols.card := by
    have h : (rows.card : ℂ) = (cols.card : ℂ) := calc
      (rows.card : ℂ) = ∑ i ∈ rows, (1 : ℂ) := by simp
      _ = ∑ i ∈ rows, ∑ j ∈ cols, U i j * star (U i j) :=
        Finset.sum_congr rfl fun i hi => (hrow i hi).symm
      _ = ∑ j ∈ cols, ∑ i ∈ rows, U i j * star (U i j) := Finset.sum_comm
      _ = ∑ j ∈ cols, (1 : ℂ) := Finset.sum_congr rfl hcol
      _ = (cols.card : ℂ) := by simp
    exact_mod_cast h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  exact hcard

/-- Among line vertices with a nonempty row, equality of the outgoing
neighborhoods is exactly equality of the targets of the two arcs. -/
theorem line_rows_equal_iff_target {V E : Type} (src dst : E → V) (a b : E)
    (nonempty : ((lineOfArcs src dst).outNbrs a).Nonempty) :
    (lineOfArcs src dst).outNbrs b = (lineOfArcs src dst).outNbrs a ↔ dst b = dst a := by
  constructor
  · intro rows
    obtain ⟨next, hnext⟩ := nonempty
    have other : next ∈ (lineOfArcs src dst).outNbrs b := rows.symm ▸ hnext
    exact (mem_outNbrs.mp other).trans (mem_outNbrs.mp hnext).symm
  · intro same
    rw [line_of_arcs_out_nbrs, line_of_arcs_out_nbrs, same]

/-- A line vertex of degree k in a unitary line digraph has exactly k minus
one other vertices with the same outgoing neighborhood. This is the set
used in [Severini2003], Theorem 3. -/
theorem other_equal_line_rows_count {V E : Type} [Fintype E] [DecidableEq E]
    (src dst : E → V) (unitary : IsUnitaryDigraph (lineOfArcs src dst)) (a : E) :
    {b : E | b ≠ a ∧ (lineOfArcs src dst).outNbrs b =
      (lineOfArcs src dst).outNbrs a}.ncard = ((lineOfArcs src dst).outNbrs a).ncard - 1 := by
  have nonempty := outNbrs_nonempty_of_isUnitaryDigraph (lineOfArcs src dst) unitary a
  have rows : {b : E | b ≠ a ∧ (lineOfArcs src dst).outNbrs b =
      (lineOfArcs src dst).outNbrs a} = {b : E | dst b = dst a} \ {a} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
      line_rows_equal_iff_target src dst a b nonempty, and_comm]
  have owns : a ∈ {b : E | dst b = dst a} := rfl
  rw [rows, Set.ncard_sdiff_singleton_of_mem owns, line_of_arcs_out_degree]
  exact congrArg (fun size : ℕ => size - 1)
    (arc_degree_balance_of_unitary_lineOfArcs src dst unitary (dst a))

/-- Degree balance on actual arc fibers gives a complex unitary with exactly the line digraph
support. The block labels may be restricted to the set of endpoints of arcs. -/
theorem isUnitaryDigraph_lineOfArcs_of_arc_degree_balance {V E : Type}
    [Fintype E] [DecidableEq E] (src dst : E → V)
    (h : ∀ v, Nat.card {e : E // dst e = v} = Nat.card {e : E // src e = v}) :
    IsUnitaryDigraph (lineOfArcs src dst) := by
  classical
  let endpoints := (Finset.univ : Finset (E ⊕ E)).image (Sum.elim dst src)
  let r (e : E) : endpoints := ⟨dst e, Finset.mem_image.mpr ⟨Sum.inl e, Finset.mem_univ _, rfl⟩⟩
  let c (e : E) : endpoints := ⟨src e, Finset.mem_image.mpr ⟨Sum.inr e, Finset.mem_univ _, rfl⟩⟩
  apply isUnitaryDigraph_of_fiber_complete (lineOfArcs src dst) r c
  · intro e f
    change dst e = src f ↔ r e = c f
    exact ⟨fun h => Subtype.ext h, fun h => congrArg (fun z : endpoints => z.val) h⟩
  · intro v
    have hr : {e : E // r e = v} ≃ {e : E // dst e = v.1} :=
      Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
    have hc : {e : E // c e = v} ≃ {e : E // src e = v.1} :=
      Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
    rw [Nat.card_congr hr, Nat.card_congr hc]
    exact h v.1

/-- For [Severini2003], Theorem 3, a line digraph on finite labeled arcs is the support pattern
of a complex unitary exactly when the incident arc counts agree at every vertex. -/
theorem isUnitaryDigraph_lineOfArcs_iff {V E : Type} [Fintype E] [DecidableEq E]
    (src dst : E → V) :
    IsUnitaryDigraph (lineOfArcs src dst) ↔
      ∀ v, Nat.card {e : E // dst e = v} = Nat.card {e : E // src e = v} :=
  ⟨arc_degree_balance_of_unitary_lineOfArcs src dst,
    isUnitaryDigraph_lineOfArcs_of_arc_degree_balance src dst⟩

/-- For [Severini2003], Corollary 1, a line digraph with the two strong quadrangularity
conditions and the standing nonempty-neighborhood assumptions of Section 2 is the support
pattern of a complex unitary. -/
theorem isUnitaryDigraph_lineOfArcs_of_stronglyQuadrangular {V E : Type}
    [Fintype E] [DecidableEq E] (src dst : E → V)
    (houtSQ : OutStronglyQuadrangular (lineOfArcs src dst))
    (hinSQ : InStronglyQuadrangular (lineOfArcs src dst))
    (hout : ∀ e, ((lineOfArcs src dst).outNbrs e).Nonempty)
    (hin : ∀ e, ((lineOfArcs src dst).inNbrs e).Nonempty) :
    IsUnitaryDigraph (lineOfArcs src dst) :=
  theorem1 _ (line_of_arcs_specular src dst) houtSQ hinSQ hout hin

/-- The line digraph of finite Cayley arcs has a unitary realization. Labels may produce the same
group element, in which case the corresponding parallel arcs are kept distinct. -/
theorem isUnitaryDigraph_cayley_lineOfArcs {G A : Type} [Group G] [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq A] (generator : A → G) :
    IsUnitaryDigraph
      (lineOfArcs (Prod.fst : G × A → G) (fun e => e.1 * generator e.2)) := by
  apply isUnitaryDigraph_lineOfArcs_of_arc_degree_balance
  intro v
  let e : {a : G × A // a.1 * generator a.2 = v} ≃ {a : G × A // a.1 = v} :=
    { toFun := fun a => ⟨(v, a.1.2), rfl⟩
      invFun := fun a => ⟨(v * (generator a.1.2)⁻¹, a.1.2), by simp [mul_assoc]⟩
      left_inv := by
        rintro ⟨⟨g, a⟩, h⟩
        apply Subtype.ext
        change (v * (generator a)⁻¹, a) = (g, a)
        rw [← h]
        simp [mul_assoc]
      right_inv := by
        rintro ⟨⟨g, a⟩, h⟩
        apply Subtype.ext
        exact Prod.ext h.symm rfl }
  exact Nat.card_congr e

/-- For [Severini2003], Corollary 3, the line digraph of a Cayley digraph for a finite generator
set is the support pattern of a complex unitary. Its arcs are indexed by the starting vertex
and a generator in that set. -/
theorem isUnitaryDigraph_cayley_set_lineOfArcs {G : Type} [Group G] [Fintype G]
    [DecidableEq G] (S : Finset G) :
    IsUnitaryDigraph
      (lineOfArcs (Prod.fst : G × S → G) (fun e => e.1 * e.2.val)) :=
  isUnitaryDigraph_cayley_lineOfArcs (fun a : S => a.val)

end Qatlib.Papers.UnitaryDigraph.MainResults.LineUnitary
