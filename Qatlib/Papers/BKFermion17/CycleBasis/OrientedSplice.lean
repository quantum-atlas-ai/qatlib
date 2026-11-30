/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BKFermion17.QubitAlgebra.Relations
import Mathlib.Tactic.Ring

/-!
# Splicing BKSF loop words at a common edge

[Setia and Whitfield, *Bravyi–Kitaev Superfast simulation of electronic
structure on a quantum computer*, arXiv:1712.00446v3](https://arxiv.org/pdf/1712.00446v3),
Eqs. (26), (28)–(31). The operator for an increasing edge is the actual
Pauli matrix in the pinned graph model. Reversing travel along the edge
changes its sign. When two words meet at opposite traversals of the
same edge, its negative square cancels against the two factors of `i`.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.BKFermion17.GraphWords
open Qatlib.Papers.BKFermion17.QubitAlgebra

namespace Qatlib.Papers.BKFermion17.CycleBasis

/-- An indexed graph edge equipped with a direction of traversal. -/
structure EdgeStep (E : ℕ) where
  /-- The underlying edge. -/
  index : Fin E
  /-- Whether to traverse from the larger to the smaller endpoint. -/
  backwards : Bool

variable {M E : ℕ}

/-- Reverse the direction of the same edge. -/
def EdgeStep.reverse (e : EdgeStep E) : EdgeStep E :=
  ⟨e.index, !e.backwards⟩

/-- The initial vertex of the step in the indexed graph. -/
def EdgeStep.source (e : EdgeStep E) (G : IndexedGraph M E) : Fin M :=
  if e.backwards then G.right e.index else G.left e.index

/-- The terminal vertex of the step in the indexed graph. -/
def EdgeStep.target (e : EdgeStep E) (G : IndexedGraph M E) : Fin M :=
  if e.backwards then G.left e.index else G.right e.index

/-- Reversal interchanges the physical endpoints. -/
theorem reverse_swaps_endpoints (G : IndexedGraph M E) (e : EdgeStep E) :
    e.reverse.source G = e.target G ∧ e.reverse.target G = e.source G := by
  obtain ⟨j, b⟩ := e
  cases b <;> simp [EdgeStep.reverse, EdgeStep.source, EdgeStep.target]

noncomputable section

/-- The physical Pauli operator of an oriented edge, with the source sign convention. -/
def orientedEdgeOperator (G : IndexedGraph M E) (e : EdgeStep E) :
    Matrix (Reg E) (Reg E) ℂ :=
  if e.backwards then -edgeOperator G e.index else edgeOperator G e.index

/-- Reversing a physical edge multiplies its operator by minus one. -/
theorem orientedEdgeOperator_reverse (G : IndexedGraph M E) (e : EdgeStep E) :
    orientedEdgeOperator G e.reverse = -orientedEdgeOperator G e := by
  obtain ⟨j, b⟩ := e
  cases b <;> simp [orientedEdgeOperator, EdgeStep.reverse]

private theorem orientedEdgeOperator_sq (G : IndexedGraph M E) (e : EdgeStep E) :
    orientedEdgeOperator G e * orientedEdgeOperator G e = 1 := by
  obtain ⟨j, b⟩ := e
  cases b <;> simp [orientedEdgeOperator, edgeOperator_sq]

private theorem edge_mul_reverse (G : IndexedGraph M E) (e : EdgeStep E) :
    orientedEdgeOperator G e * orientedEdgeOperator G e.reverse = -1 := by
  rw [orientedEdgeOperator_reverse, mul_neg, orientedEdgeOperator_sq]

/-- Equation (26), the length-normalized product in the given traversal order. -/
def cycleWordOperator (G : IndexedGraph M E) (word : List (EdgeStep E)) :
    Matrix (Reg E) (Reg E) ℂ :=
  (Complex.I ^ word.length) • (word.map (orientedEdgeOperator G)).prod

private theorem word_product_splice (G : IndexedGraph M E) (p q : List (EdgeStep E))
    (e : EdgeStep E) :
    ((p ++ [e]).map (orientedEdgeOperator G)).prod *
      ((e.reverse :: q).map (orientedEdgeOperator G)).prod =
        -(((p ++ q).map (orientedEdgeOperator G)).prod) := by
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  rw [mul_assoc, ← mul_assoc (orientedEdgeOperator G e), edge_mul_reverse]
  simp

private theorem phase_splice (a b : ℕ) :
    Complex.I ^ (a + 1) * Complex.I ^ (b + 1) = -(Complex.I ^ (a + b)) := by
  calc
    _ = Complex.I ^ (a + b) * (Complex.I * Complex.I) := by
      rw [pow_succ Complex.I a, pow_succ Complex.I b, pow_add Complex.I a b]
      ring
    _ = _ := by rw [Complex.I_mul_I, mul_neg_one]

/-- The shared-edge splice law. The direction and the two powers of `i`
are accounted for explicitly in Eqs. (28)–(30). -/
theorem cycleWordOperator_splice (G : IndexedGraph M E) (p q : List (EdgeStep E))
    (e : EdgeStep E) :
    cycleWordOperator G (p ++ [e]) * cycleWordOperator G (e.reverse :: q) =
      cycleWordOperator G (p ++ q) := by
  unfold cycleWordOperator
  rw [smul_mul_smul_comm, word_product_splice]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    phase_splice, neg_smul, smul_neg, neg_neg]

/-- Equation (31), for traversals cut at opposite directions of the same edge. -/
theorem stabilized_spliced_word (G : IndexedGraph M E) (p q : List (EdgeStep E))
    (e : EdgeStep E) (ψ : Reg E → ℂ)
    (hp : cycleWordOperator G (p ++ [e]) *ᵥ ψ = ψ)
    (hq : cycleWordOperator G (e.reverse :: q) *ᵥ ψ = ψ) :
    cycleWordOperator G (p ++ q) *ᵥ ψ = ψ := by
  rw [← cycleWordOperator_splice G p q e, ← Matrix.mulVec_mulVec, hq, hp]

end
end Qatlib.Papers.BKFermion17.CycleBasis
