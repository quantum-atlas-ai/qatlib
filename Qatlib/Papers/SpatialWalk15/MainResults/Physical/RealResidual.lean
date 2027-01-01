/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CompatibleRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Taking real parts of the actual rescaled graph equation

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}
variable {γ e T : ℝ} {ψ Z : EuclideanSpace ℂ V}


/-- Free driver with the sign convention of equation (1). -/
def driver (G : SimpleGraph V) (γ : ℝ) := -(γ:ℂ) • G.adjMatrix ℂ

omit [Fintype V] [DecidableEq V] in
/-- Every real rate gives a Hermitian free driver. -/
theorem driver_hermitian (G : SimpleGraph V) (γ : ℝ) : (driver G γ).IsHermitian := by
  rw [driver,← Complex.ofReal_neg]
  exact (graph_hermitian G).smul (show IsSelfAdjoint ((-γ:ℝ):ℂ) from Complex.conj_ofReal _)

omit [DecidableEq V] in
/-- Taking real parts cannot increase the Euclidean norm. -/
theorem real_norm (Z : EuclideanSpace ℂ V) :
    mass Finset.univ (fun v => (Z v).re) ≤ ‖Z‖ := by
  apply (sq_le_sq₀ (mass_nonneg _ _) (norm_nonneg _)).mp
  rw [mass_sq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- Real residual in the graph basis for the marked operator. -/
theorem graph_residual (G : SimpleGraph V) (i : V) (γ e : ℝ)
    (Z : EuclideanSpace ℂ V) (v : V) :
    (op (shifted (driver G γ-mark i) e) Z v).re =
      -γ*(∑ w ∈ G.neighborFinset v, (Z w).re) -
        (if v = i then (Z v).re else 0) - e*(Z v).re := by
  rw [shifted_eval,PiLp.sub_apply,driver,map_sub,_root_.sub_apply,PiLp.sub_apply,
    map_smul,_root_.smul_apply,PiLp.smul_apply,smul_eq_mul,at_vertex,
    adjMatrix_mulVec_apply,mark_value,PiLp.smul_apply,smul_eq_mul,ket_at,
    PiLp.smul_apply,smul_eq_mul]
  by_cases hv : v = i <;> simp [hv,Complex.mul_re,Complex.re_sum]

/-- The signed rescaling of the true graph equation produces exactly
the real tree equation, with no replacement of the adjacency matrix. -/
theorem rescaled_equation (hk : K*γ = 1/B) (G : SimpleGraph V) (i : V) (e : ℝ)
    (Z : EuclideanSpace ℂ V) (v : V) :
    (-e*K)*(Z v).re = (∑ w ∈ G.neighborFinset v, (Z w).re)/B +
      (if v = i then K*(Z v).re else 0) +
      K*(op (shifted (driver G γ-mark i) e) Z v).re := by
  rw [graph_residual]
  have ht := congrArg (fun t => t*(∑ w ∈ G.neighborFinset v, (Z w).re)) hk
  dsimp at ht
  rw [one_div,inv_mul_eq_div] at ht
  split <;> linarith

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
