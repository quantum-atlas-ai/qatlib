/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexCuts
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexSymmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Minimum cuts of the physical simplex graph

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- A nonneighbor exists for each vertex as soon as M ≥ 2. -/
theorem remote (hm : 2 ≤ m) (u : Vertex m) :
    ∃ v, v ≠ u ∧ adjacency m u v = 0 := by
  let E := insert u (neighbors (adjacency m) u)
  have hb : E.card ≤ m+1 := by
    exact (Finset.card_insert_le _ _).trans_eq (congrArg (·+1) (regular u))
  have hc : E.card < (Finset.univ : Finset (Vertex m)).card := by
    rw [Finset.card_univ,card]
    nlinarith
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simpa [E,neighbor] using (show ∃ v, v ∉ E from ⟨v,hv⟩)

/-- The vertex and edge connectivities both equal M, by actual minimal
cuts. No transitivity-based degree shortcut is needed. -/
theorem cuts (hm : 2 ≤ m) : vertexConnectivity (adjacency m) m ∧
    edgeConnectivity (adjacency m) m := by
  have hn : 2*m ≤ Fintype.card (Vertex m) := by rw [card]; nlinarith
  have hp : 0 < Fintype.card (Vertex m) := by rw [card]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hp
  obtain ⟨v,hv,he⟩ := remote hm u
  exact tight hn reverse_edge (robust m) (loopless u) hv he (regular u)

/-- All basic combinatorial assertions in the simplex section hold
simultaneously for the physical graph. -/
theorem graph (hm : 2 ≤ m) :
    Fintype.card (Vertex m) = m*(m+1) ∧
    (∀ u, (neighbors (adjacency m) u).card = m) ∧
    (∀ u v : Vertex m, ∃ e : Equiv.Perm (Vertex m), e u = v ∧
      ∀ z w, adjacency m (e z) (e w) = adjacency m z w) ∧
    vertexConnectivity (adjacency m) m ∧ edgeConnectivity (adjacency m) m :=
  ⟨card m,regular,transitive,cuts hm⟩

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
