/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.PredicateFour.FamilySupport
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Cost
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# MaxCut as a Boolean instance of Definition 4

An arbitrary finite simple graph yields nonconstant predicates
with the full-scope coefficient −1/2, with distinct scopes and
at most one common variable between different clauses.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Counterexample

open PredicateFour.CSPModel PredicateFour.Typicality PredicateFour.CSPFamily
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [Fintype G.edgeSet]

omit [Fintype V] [DecidableEq V] in
/-- A numbering of the unordered edges by the required clause index. -/
def number : Fin G.edgeFinset.card ≃ ↥G.edgeFinset :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

variable (h : 0 < G.edgeFinset.card)

/-- The unweighted MaxCut CSP, with one constraint for every edge. -/
def ofGraph : CSPInstance V where
  m := G.edgeFinset.card
  hm := h
  con i := xorPredicate (number G i).val.toFinset (-1)

/-- Each scope has exactly two distinct variables. -/
theorem width (i : Fin (ofGraph G h).m) : ((ofGraph G h).con i).scope.card = 2 :=
  SimpleGraph.card_toFinset_mem_edgeFinset (number G i)

/-- Each predicate has a nonzero coefficient on its entire scope. -/
theorem full (i : Fin (ofGraph G h).m) (z : V → Bool) :
    ((ofGraph G h).con i).val z =
      (1 - charFun ((ofGraph G h).con i).scope z) / 2 := by
  simp [ofGraph,xorPredicate,sub_eq_add_neg]

/-- Each predicate is Boolean. -/
theorem boolean (i : Fin (ofGraph G h).m) (z : V → Bool) :
    ((ofGraph G h).con i).val z = 0 ∨ ((ofGraph G h).con i).val z = 1 := by
  rw [full]
  rcases PredicateFour.FamilySupport.charFun_eq_one_or_neg_one ((ofGraph G h).con i).scope z
    with he|he <;> norm_num [he]

/-- Definition 4 holds even if the graph has triangles. -/
theorem no_overlap : NoOverlapping (ofGraph G h) := by
  intro i j hij
  by_contra! hx
  let A := ((ofGraph G h).con i).scope
  let B := ((ofGraph G h).con j).scope
  have hi : A ∩ B = A :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [show A.card = 2 from width G h i];exact hx)
  have hj : A ∩ B = B :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [show B.card = 2 from width G h j];exact hx)
  have he : (number G i).val.toFinset = (number G j).val.toFinset := hi.symm.trans hj
  apply hij
  apply (number G).injective
  apply Subtype.ext
  exact Sym2.ext fun v => by rw [← Sym2.mem_toFinset,← Sym2.mem_toFinset,he]

/-- The occurrence count equals the ordinary graph degree. -/
theorem occurrences [G.LocallyFinite] (v : V) :
    (Finset.univ.filter fun i => v ∈ ((ofGraph G h).con i).scope).card = G.degree v := by
  rw [Finset.card_filter,← SimpleGraph.card_incidenceFinset_eq_degree,
    SimpleGraph.incidenceFinset_eq_filter,Finset.card_filter,← Finset.sum_attach G.edgeFinset]
  change (∑ i, if v ∈ (number G i).val.toFinset then 1 else 0) = _
  simp only [Sym2.mem_toFinset]
  exact (number G).sum_comp (fun e => if v ∈ e.val then 1 else 0)

/-- The uniform baseline of every graph in this family is exactly a half. -/
theorem baseline : mu (ofGraph G h) = 1/2 := by
  have hm : 0 < ((ofGraph G h).m : ℝ) := Nat.cast_pos.mpr h
  have hc (i : Fin (ofGraph G h).m) : constraintMean ((ofGraph G h).con i) = 1/2 :=
    constraintMean_xor (S := (number G i).val.toFinset)
      (Finset.card_pos.mp (by rw [SimpleGraph.card_toFinset_mem_edgeFinset];decide)) (-1)
  simp only [mu,hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

omit [Fintype V] in
private theorem edge_character (z : V → Bool) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    charFun e.toFinset z = parity z e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : u ≠ v := (show G.Adj u v from SimpleGraph.mem_edgeFinset.mp he).ne
    rw [Sym2.toFinset_mk_eq,charFun,Finset.prod_insert (by simpa using huv),
      Finset.prod_singleton,parity_mk]
    cases z u <;> cases z v <;>
      norm_num [sgn,Qatlib.Papers.QAOADepthCut22.MainResults.Definitions.sgn]

/-- The value on every assignment agrees with the diagonal cost in
the original depth-one MaxCut circuit. -/
theorem value : satValue (ofGraph G h) = cut G.edgeFinset := by
  funext z
  rw [satValue,cut,← Finset.sum_attach G.edgeFinset]
  simp_rw [full]
  refine Eq.trans ?_ ((number G).sum_comp (fun e => (1 - parity z e.val)/2))
  exact Finset.sum_congr rfl fun i _ => by
    change (1 - charFun (number G i).val.toFinset z) / 2 = _
    rw [edge_character G z _ (number G i).property]

end Qatlib.Papers.QAOACSP16.MainResults.Counterexample
