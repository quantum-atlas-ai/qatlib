/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Schur
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The graph Hamiltonian at a specified degree scale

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

/-- Reciprocal scaling by a real degree parameter, e.g. d or np. -/
def scaledGraph (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) :=
  ((d⁻¹:ℝ):ℂ) • G.adjMatrix ℂ

/-- The Hamiltonian in equation (1), including both minus signs. -/
def graphWalk (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (γ : ℝ) :=
  -(γ:ℂ) • G.adjMatrix ℂ - mark i

/-- Probability of observing the marked vertex on a graph at a given time. -/
def hit (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (γ t : ℝ) :=
  ‖walk (graphWalk G i γ) t (initial V) i‖^2

omit [Fintype V] in
/-- The minus sign of the physical search multiplies the entire generator. -/
theorem graphWalk_eq (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d a : ℝ) :
    graphWalk G i (a/d) = ((-1:ℝ):ℂ) • plusOracle (scaledGraph G d) a (ket i) := by
  rw [graphWalk,plusOracle,scaledGraph,target_ket,Complex.ofReal_neg,Complex.ofReal_one,
    neg_one_smul,neg_add,neg_smul,← mul_smul,← Complex.ofReal_mul,← div_eq_mul_inv]
  rfl

/-- Agreement between the graph measurement and the general lemma. -/
theorem hit_eq (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d a t : ℝ) :
    hit G i (a/d) t = searchProb (scaledGraph G d) (initial V) (ket i) a t (-1) := by
  rw [searchProb,read_ket,hit,graphWalk_eq]

omit [Fintype V] [DecidableEq V] in
/-- The free generator is Hermitian for every real scale. -/
theorem scaled_hermitian (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) :
    (scaledGraph G d).IsHermitian :=
  (graph_hermitian G).smul (show IsSelfAdjoint ((d⁻¹:ℝ):ℂ) from Complex.conj_ofReal _)

/-- At the actual degree the uniform state is a unit-energy eigenstate. -/
theorem scaled_top (hg : G.IsRegularOfDegree k) (hk : 0 < k) :
    op (scaledGraph G k) (initial V) = initial V := by
  have hz : (k:ℂ) ≠ 0 := by positivity
  rw [scaledGraph,map_smul,_root_.smul_apply,regular_top hg,← mul_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast,inv_mul_cancel₀ hz,one_smul]

/-- The normalized adjacency has all singular values at most one. -/
theorem scaled_contraction (hg : G.IsRegularOfDegree k) (hk : 0 < k)
    (x : EuclideanSpace ℂ V) : ‖op (scaledGraph G k) x‖ ≤ ‖x‖ := by
  have hp : (0:ℝ) < k := by positivity
  rw [scaledGraph,map_smul,_root_.smul_apply,scale_norm,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp]
  exact adjacency_bound hg x

/-- The squared outgoing norm is the inverse degree. -/
theorem scaled_column (hg : G.IsRegularOfDegree k) (hk : 0 < k) (i : V) :
    (k:ℝ) * ‖op (scaledGraph G k) (ket i)‖^2 = 1 := by
  have hp : (0:ℝ) < k := by positivity
  rw [scaledGraph,map_smul,_root_.smul_apply,scale_norm,mul_pow,sq_abs,
    column_square,hg.degree_eq]
  field_simp

/-- The marked site's return is zero even after rescaling. -/
theorem scaled_loopless (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) (i : V) :
    ⟪ket i,op (scaledGraph G d) (ket i)⟫_ℂ = 0 := by
  rw [scaledGraph,map_smul,_root_.smul_apply,inner_smul_right,loopless,mul_zero]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
