/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EdgeBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact mass of a labelled graph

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

/-- Probability of a graph property in Mathlib's G(n,p) law. -/
def chance (p : unitInterval) (S : Set (SimpleGraph V)) :=
  (binomialRandom V p).real S

/-- Point mass of one particular labelled graph. -/
def atom (p : unitInterval) (G : SimpleGraph V) := chance p {G}

/-- One Bernoulli factor. -/
def weight (p : unitInterval) (b : Bool) : ℝ := if b then (p:ℝ) else 1-p

omit [DecidableEq V] in
/-- There is no binomial coefficient in the mass of a particular graph. -/
theorem atom_formula (p : unitInterval) (G : SimpleGraph V) :
    atom p G = (p:ℝ)^G.edgeSet.ncard *
      (1-p:ℝ)^((Fintype.card V).choose 2 - G.edgeSet.ncard) := by
  simp only [atom,chance,measureReal_def,binomialRandom_singleton,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.coe_toReal,unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq,Nat.card_eq_fintype_card]

/-- The bits set to one are indexed by the actual edge set. -/
def present (G : SimpleGraph V) : {e : EdgeIndex V // bits G e = true} ≃ G.edgeSet where
  toFun e := ⟨e.val.val,of_decide_eq_true e.property⟩
  invFun u := ⟨⟨u.val,G.edgeSet_subset_compl_diagSet u.property⟩,decide_eq_true u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of positive bits agrees with the set cardinality. -/
theorem present_count (G : SimpleGraph V) :
    (Finset.univ.filter fun e => bits G e = true).card = G.edgeSet.ncard := by
  rw [← Fintype.card_subtype,← Nat.card_coe_set_eq,← Nat.card_congr (present G),
    Nat.card_eq_fintype_card]

/-- Factorization over unordered edges, for all p including 0 and 1. -/
theorem atom_product (p : unitInterval) (G : SimpleGraph V) :
    atom p G = ∏ e, weight p (bits G e) := by
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun e => bits G e = true)
  rw [present_count,Finset.card_univ,edge_count] at hc
  simp only [atom_formula,weight,Finset.prod_ite,Finset.prod_const,present_count]
  rw [← hc,Nat.add_sub_cancel_left]

/-- At p=1/2 the law is uniform on all labelled simple graphs. -/
theorem fair_graph (G : SimpleGraph V) (p : unitInterval) (hp : (p:ℝ) = 1/2) :
    atom p G = 1/(Fintype.card (SimpleGraph V):ℝ) := by
  have he : ∀ e, weight p (bits G e) = 1/2 := by
    intro e
    simp only [weight,hp]
    split <;> norm_num
  rw [atom_product]
  simp only [he,Finset.prod_const,Finset.card_univ,edge_count,labelled_count,
    Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
