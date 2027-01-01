/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Detuning
public import Qatlib.Papers.SpatialWalk15.MainResults.Lemma2SearchOptimality
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Scale
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Connecting the spectral estimates to a simple graph

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}

open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.SpatialWalk15.MainResults.Lemma2SearchOptimality

/-- The paper's original uniform register in Euclidean coordinates. -/
def initial (V : Type) [Fintype V] := toEuclidean_fromVec (Uniform V)

omit [DecidableEq V] in
/-- Amplitude of each vertex. -/
theorem initial_at (i : V) : initial V i = (ρ (Fintype.card V):ℂ) := by
  rw [ρ,Complex.ofReal_inv]
  rfl

omit [DecidableEq V] in
/-- Normalization follows from the existing physical state bridge. -/
theorem initial_norm (h : 0 < Fintype.card V) : ‖initial V‖ = 1 :=
  (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_uniform h)

/-- Reading a marked coordinate with the rank-one bra. -/
theorem read_ket (i : V) (x : EuclideanSpace ℂ V) : ⟪ket i,x⟫_ℂ = x i := by
  rw [ket,EuclideanSpace.inner_single_left,map_one,one_mul]

/-- The mark in the initial superposition has positive real overlap. -/
theorem initial_overlap (i : V) : ⟪initial V,ket i⟫_ℂ = (ρ (Fintype.card V):ℂ) := by
  rw [← _root_.inner_conj_symm,read_ket,initial_at,Complex.conj_ofReal]

omit [Fintype V] [DecidableEq V] in
/-- Adjacency on the original vertices is Hermitian. -/
theorem graph_hermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℂ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [SimpleGraph.adjMatrix_apply,G.adj_comm j i]

/-- Transfer the existing adjacency eigenvector equation into physical space. -/
theorem regular_top (h : G.IsRegularOfDegree k) :
    op (G.adjMatrix ℂ) (initial V) = (k:ℂ) • initial V := by
  ext1 i
  rw [at_vertex]
  exact congrFun (adjMatrix_regular_uniform_eigenvector G h) i

/-- The column at a vertex is the indicator of its neighbor set. -/
theorem column_at (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    op (G.adjMatrix ℂ) (ket i) j = if G.Adj j i then 1 else 0 := by
  rw [at_vertex,mulVec,dotProduct]
  simp [ket_at,mul_ite,SimpleGraph.adjMatrix_apply]

/-- The adjacency matrix has no return in one step. -/
theorem loopless (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ⟪ket i,op (G.adjMatrix ℂ) (ket i)⟫_ℂ = 0 := by
  simp [read_ket,column_at]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
