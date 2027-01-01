/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PreferredBasis
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.OrbitCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlling regular adjacency directly on zero-sum eigenvectors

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
variable {V : Type} [Fintype V] [DecidableEq V] {u v w i j : V} {G : SimpleGraph V}
variable {n k r m : ℕ} {γ t a b c d ε δ η σ : ℝ}
variable {H : Matrix V V ℂ} {ψ x y s : EuclideanSpace ℂ V}


/-- A two-sided bound on the actual zero-sum eigenvectors gives both
the regular one-sided diagonalization and the normalized operator gap. -/
theorem regular_criterion (hg : G.IsRegularOfDegree k) (hk : 0 < k)
    (hn : 0 < Fintype.card V) (hc : 0 ≤ c) (hl : c < 1)
    (h : ∀ {f : V → ℂ} {a : ℝ}, G.adjMatrix ℂ *ᵥ f = (a:ℂ) • f →
      ∑ i, f i = 0 → f ≠ 0 → |a| ≤ c*k) :
    ConnectedBand G k c ∧ Gap (scaledGraph G k) (initial V) c := by
  have ht : op (G.adjMatrix ℂ) (initial V) = ((k:ℝ):ℂ) • initial V := by
    rw [Complex.ofReal_natCast,regular_top hg]
  have hp : (0:ℝ) < k := by positivity
  have hb {x : EuclideanSpace ℂ V} {a : ℝ} (hx : x ≠ 0) (ho : ⟪initial V,x⟫_ℂ = 0)
      (he : op (G.adjMatrix ℂ) x = (a:ℂ) • x) : |a| ≤ c*k := by
    have hf : x.ofLp ≠ 0 := fun e => hx (by ext1 i; exact congrFun e i)
    apply h _ (Orbit.zero_sum hn ho) hf
    funext i
    rw [← at_vertex,he]
    rfl
  have hu (x) (ho : ⟪initial V,x⟫_ℂ = 0)
      (hx : op (G.adjMatrix ℂ) x = ((k:ℝ):ℂ) • x) : x = 0 := by
    by_contra he
    linarith [hb he ho hx,le_abs_self (k:ℝ),mul_lt_mul_of_pos_right hl hp]
  obtain ⟨e,i,E,hi,hv,he⟩ := preferred_basis (graph_hermitian G) (initial_norm hn) ht hu
  have hoff (j) (hj : j ≠ i) : |E j/(k:ℝ)| ≤ c := by
    have ho : ⟪initial V,e j⟫_ℂ = 0 := by
      rw [← hi]
      exact e.orthonormal.2 hj.symm
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hb (e.orthonormal.ne_zero j) ho (hv j)
  refine ⟨⟨hg,hk,e,i,E,hi,hv,he,fun j hj => (le_abs_self _).trans (hoff j hj)⟩,?_⟩
  rw [← hi]
  exact spectral_gap e i (fun j => E j/(k:ℝ)) (scaled_hermitian _ _)
    (fun j => normalize_level _ (hv j) _) (by rw [he,div_self hp.ne']) hc hl hoff

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
