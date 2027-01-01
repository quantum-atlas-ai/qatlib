/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Covariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second moment of the total centered adjacency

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

/-- Sum of all entries of A−EA, counting a present edge twice. -/
def totalNoise (p : unitInterval) (G : SimpleGraph V) :=
  ∑ i, ∑ j, noise p G s(i,j)

/-- Each ordered pair contributes at most twice the single-edge
variance bound when contracted against the full sum. -/
theorem total_covariance (p : unitInterval) (i j : V) :
    mean p (fun G => noise p G s(i,j) * totalNoise p G) ≤ 2*(p:ℝ) := by
  unfold totalNoise
  simp_rw [Finset.mul_sum,mean_sum]
  refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    noise_covariance p i j u v).trans_eq ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun u v =>
    if j = u then if i = v then (p:ℝ) else 0 else 0)]
  simp [two_mul]

/-- The variance of the degree sum is at most 2 n²p. -/
theorem total_second (V : Type) [Fintype V] [DecidableEq V] (p : unitInterval) :
    mean p (fun G : SimpleGraph V => totalNoise p G ^ 2) ≤
      2*Fintype.card V*scale (Fintype.card V) p := by
  have he : ∀ G : SimpleGraph V, totalNoise p G ^ 2 =
      ∑ i, ∑ j, noise p G s(i,j) * totalNoise p G := by
    intro G
    rw [sq]
    simp only [← Finset.sum_mul]
    rfl
  simp_rw [he,mean_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    total_covariance p i j).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,scale]
  ring

/-- Uniform expectation of the perturbation in the prepared input. -/
def drift (p : unitInterval) (G : SimpleGraph V) :=
  ⟪initial V,op (perturb p G) (initial V)⟫_ℂ

/-- Action on the uniform state is a centered row sum per vertex. -/
theorem row_first (p : unitInterval) (G : SimpleGraph V) (i : V) :
    op (perturb p G) (initial V) i =
      (((scale (Fintype.card V) p)⁻¹ * (∑ j, noise p G s(i,j)) *
        ρ (Fintype.card V) : ℝ):ℂ) := by
  simpa [rowSum,mulVec,dotProduct,centered] using applied_power p G 1 i

/-- Exact scaling from the global degree sum to the uniform drift. -/
theorem drift_eq (p : unitInterval) (G : SimpleGraph V) :
    drift p G =
      ((totalNoise p G/((Fintype.card V:ℝ)*scale (Fintype.card V) p):ℝ):ℂ) := by
  rw [drift,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,totalNoise,
    Finset.sum_div,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,initial_at,Complex.star_def,Complex.conj_ofReal,row_first,← Complex.ofReal_mul]
  congr 1
  rw [mul_assoc _ (ρ _) (ρ _),← sq,rho_sq,div_eq_mul_inv _ ((Fintype.card V:ℝ)*_),mul_inv]
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
