/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseShift
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PrincipalFailure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical two-endpoint transfer protocol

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Two specified site energies in the positive convention. -/
def ends (i j : V) := mark i + mark j

/-- Actual graph Hamiltonian with site energies −1 at the two endpoints.
All graph edges have weight −1/d. -/
def transferMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) (d : ℝ) :=
  -(scaledGraph G d + ends i j)

/-- Single-excitation transfer probability, on the full graph. -/
def transmit (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) (d t : ℝ) :=
  ‖⟪ket j,walk (transferMatrix G i j d) t (ket i)⟫_ℂ‖^2

omit [Fintype V] in
/-- The physical matrix is Hermitian. -/
theorem ends_hermitian (i j : V) : (ends i j).IsHermitian :=
  (mark_hermitian _).add (mark_hermitian _)

omit [Fintype V] in
/-- The two sites enter the Hamiltonian symmetrically. -/
theorem ends_comm (i j : V) : ends i j = ends j i := by rw [ends,ends,add_comm]

/-- Passing between the two global sign conventions reverses time. -/
theorem reverse_clock (H : Matrix V V ℂ) (t : ℝ) : walk (-H) t = walk H (-t) := by
  simpa using reparametrize H (-1) t

/-- The two clock conventions yield the same full-graph amplitude
after reversing time. -/
theorem transmit_eq (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) (d t : ℝ) :
    transmit G i j d t =
      ‖⟪ket j,walk (scaledGraph G d + ends i j) (-t) (ket i)⟫_ℂ‖^2 := by
  rw [transmit,transferMatrix,reverse_clock]

/-- One of the endpoints is a valid local trial site if it is outside
triangles and the other end is distant. -/
theorem transfer_local {G : SimpleGraph V} (hh : H.IsHermitian) (hs : Supported G H)
    {i j : V} (hi : TriangleFreeAt G i) (he : Far G i j) :
    LocalPotential H (ends i j) (ket i) :=
  (single_local hh hs hi).add_mark hs he

omit [Fintype V] [DecidableEq V] in
/-- The free operator has the native graph support. -/
theorem graph_support (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) :
    Supported G (scaledGraph G d) := by
  intro i j hij
  rw [graph_entry,ite_eq_right hij]

omit [Fintype V] [DecidableEq V] in
/-- Any scaled adjacency is dominated by three times itself for positive d. -/
theorem graph_dominated (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 0 < d) :
    Dominated (scaledGraph G d) (scaledGraph G d) := by
  simpa using scaled_dominated G hd (by norm_num : |(1:ℝ)| ≤ 3)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
