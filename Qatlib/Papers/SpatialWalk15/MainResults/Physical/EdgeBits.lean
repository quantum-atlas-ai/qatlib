/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.GraphRate
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent coordinates of a labelled simple graph

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r : ℕ} {p : unitInterval}

/-- A potential unoriented edge. Diagonal pairs are excluded. -/
abbrev EdgeIndex (V : Type) := ↥((Sym2.diagSet : Set (Sym2 V))ᶜ)

/-- Bits recording the actual edge set. -/
def bits (G : SimpleGraph V) (e : EdgeIndex V) : Bool := decide (e.val ∈ G.edgeSet)

/-- A simple graph determined by its labelled edge bits. -/
def realize (f : EdgeIndex V → Bool) :=
  fromEdgeSet {u | ∃ h, f ⟨u,h⟩ = true}

omit [Fintype V] [DecidableEq V] in
/-- Each edge value is exactly its input bit. -/
theorem realize_bits (f : EdgeIndex V → Bool) (e : EdgeIndex V) :
    bits (realize f) e = f e := by
  apply Bool.eq_iff_iff.mpr
  simp only [bits,decide_eq_true_eq,realize,edgeSet_fromEdgeSet,Set.mem_sdiff,Set.mem_ofPred_eq]
  exact ⟨fun h => h.1.choose_spec,fun h => ⟨⟨e.property,h⟩,e.property⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- Encoding then decoding preserves the whole graph. -/
theorem bits_realize (G : SimpleGraph V) : realize (bits G) = G := by
  apply edgeSet_injective
  rw [realize,edgeSet_fromEdgeSet]
  ext u
  simp only [Set.mem_sdiff,Set.mem_ofPred_eq,bits,decide_eq_true_eq]
  exact ⟨fun h => h.1.choose_spec,fun h => ⟨⟨G.edgeSet_subset_compl_diagSet h,h⟩,
    G.edgeSet_subset_compl_diagSet h⟩⟩

/-- Equivalence with all assignments of independent off-diagonal bits. -/
def edgeCode (V : Type) : SimpleGraph V ≃ (EdgeIndex V → Bool) where
  toFun := bits
  invFun := realize
  left_inv := bits_realize
  right_inv f := funext (realize_bits f)

/-- Number of possible edges on the given vertex type. -/
theorem edge_count (V : Type) [Fintype V] [DecidableEq V] :
    Fintype.card (EdgeIndex V) = (Fintype.card V).choose 2 :=
  Sym2.card_diagSet_compl

/-- The size of the labelled graph sample space. -/
theorem labelled_count (V : Type) [Fintype V] [DecidableEq V] :
    Fintype.card (SimpleGraph V) = 2^(Fintype.card V).choose 2 := by
  rw [Fintype.card_congr (edgeCode V),Fintype.card_fun,Fintype.card_bool,edge_count]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
