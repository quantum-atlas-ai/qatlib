/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.OrderedGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Edge energy and the positive ground-state transform

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


open Qatlib.Concepts.GraphLaplacian.LaplacianPsd

/-- The undirected boundary weight of an adjacent pair, extended by zero. -/
def edge (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : V → ℝ) (x y : V) :=
  if G.Adj x y then ψ x*ψ y else 0

/-- Directed edge contribution to the Dirichlet form. -/
def costEdge (G : SimpleGraph V) [DecidableRel G.Adj] (ψ f : V → ℝ) (x y : V) :=
  edge G ψ x y * (f x-f y)^2

/-- Each undirected edge is counted exactly once via a half sum. -/
def edgeForm (G : SimpleGraph V) [DecidableRel G.Adj] (ψ f : V → ℝ) :=
  (∑ i, ∑ j, costEdge G ψ f i j)/2

omit [Fintype V] [DecidableEq V] in
/-- Reversing an edge leaves its weight unchanged. -/
theorem edge_flip (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : V → ℝ) (x y : V) :
    edge G ψ x y = edge G ψ y x := by
  unfold edge
  exact if_congr (G.adj_comm x y) (mul_comm _ _) rfl

omit [Fintype V] [DecidableEq V] in
/-- The two orientations have the same cost. -/
theorem edge_symm (G : SimpleGraph V) [DecidableRel G.Adj] (ψ f : V → ℝ) (x y : V) :
    costEdge G ψ f x y = costEdge G ψ f y x := by
  rw [costEdge,costEdge,edge_flip G ψ x y]
  ring

omit [Fintype V] [DecidableEq V] in
/-- No signed terms remain in the edge form at a positive state. -/
theorem edge_nonneg (hp : ∀ i, 0 < ψ i) (f : V → ℝ) (x y : V) :
    0 ≤ costEdge G ψ f x y := by
  have hx := hp x
  have hy := hp y
  unfold costEdge edge
  split <;> positivity

omit [DecidableEq V] in
/-- Summation by parts for an arbitrary real weight vector. -/
theorem summation (G : SimpleGraph V) [DecidableRel G.Adj] (ψ f : V → ℝ) :
    edgeForm G ψ f = ∑ i, ∑ j, edge G ψ i j*(f i-f j)*f i := by
  let u (i j : V) := edge G ψ i j*(f i-f j)*f i
  have h (i j : V) : costEdge G ψ f i j = u i j+u j i := by
    unfold costEdge u
    rw [edge_flip G ψ j i]
    ring
  have e : (∑ i, ∑ j, u j i) = ∑ i, ∑ j, u i j := Finset.sum_comm
  unfold edgeForm
  simp_rw [h,Finset.sum_add_distrib]
  rw [e,add_self_div_two]

/-- The eigen-equation cancels all potential and diagonal terms at one site. -/
theorem cancel_site (he : IsEigenstate G W ψ E) (f : V → ℝ) (i : V) :
    (hamiltonian G W *ᵥ (ψ*f)) i - E*(ψ*f) i =
      ∑ j ∈ G.neighborFinset i, ψ j * (f i-f j) := by
  rw [hamiltonian_mulVec,degree_eq_mathlib]
  simp only [Pi.mul_apply,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [← site_eq he]
  ring

/-- Exact ground-state transform without a sign or normalization assumption on E. -/
theorem transform (he : IsEigenstate G W ψ E) (f : V → ℝ) :
    edgeForm G ψ f = qform (hamiltonian G W) (ψ*f) - E*((ψ*f) ⬝ᵥ (ψ*f)) := by
  rw [summation,qform,dotProduct,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm E,← mul_sub,cancel_site he,Finset.mul_sum]
  have h : G.neighborFinset i = Finset.univ.filter (G.Adj i) := by
    ext j
    simp [SimpleGraph.mem_neighborFinset]
  rw [h,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [edge,Pi.mul_apply]
  split <;> ring

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
