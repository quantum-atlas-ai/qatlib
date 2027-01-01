/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetPrice
public import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Vector speed along a unitary evolution

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Reset
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.ReferenceError.RefTraceError
variable {δ : ℝ}
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {D E : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv
variable {I : Type} [Fintype I] [DecidableEq I]


namespace ResetExample

/-- Evaluation on one specified vector, viewed as a continuous real-linear map. -/
def evaluate (v : QState I) : Matrix I I ℂ →L[ℝ] EuclideanSpace ℂ I :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A => toEuclidean_fromVec (A *ᵥ v)
       map_add' := fun A B => by simp only [Matrix.add_mulVec]; rfl
       map_smul' := fun r A => by simp only [Matrix.smul_mulVec]; rfl } :
         Matrix I I ℂ →ₗ[ℝ] EuclideanSpace ℂ I)

/-- Initial speed in the Euclidean norm, with no global spectral norm relaxation. -/
def speed (H : Matrix I I ℂ) (v : QState I) := ‖toEuclidean_fromVec (H *ᵥ v)‖

/-- The derivative along the evolved input. -/
theorem velocity (H : Matrix I I ℂ) (v : QState I) (t : ℝ) :
    HasDerivAt (fun s => evaluate v (HamiltonianEvolution H s))
      (evaluate v (HamiltonianEvolution H t * ((-Complex.I) • H))) t :=
  (evaluate v).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_hermitian_exp_right H t)

/-- The input-specific derivative bound is uniform in time. -/
theorem velocity_bound {H : Matrix I I ℂ} (hh : H.IsHermitian) (v : QState I) (t : ℝ) :
    ‖evaluate v (HamiltonianEvolution H t * ((-Complex.I) • H))‖ ≤ speed H v := by
  change ‖toEuclidean_fromVec ((_ * _) *ᵥ v)‖ ≤ _
  rw [←Matrix.mulVec_mulVec]
  refine (l2_norm_mulVec_fromVec_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one
      (hamiltonianEvolution_unitary hh t))).trans_eq ?_)
  rw [Matrix.smul_mulVec]
  change ‖(-Complex.I) • toEuclidean_fromVec (H *ᵥ v)‖ = _
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul,speed]

/-- Integrated speed estimate, also for a non-unit vector. -/
theorem displacement {H : Matrix I I ℂ} (hh : H.IsHermitian) (v : QState I)
    (ht : 0 ≤ δ) :
    ‖evaluate v (HamiltonianEvolution H δ - 1)‖ ≤ δ * speed H v := by
  let f (s : ℝ) := evaluate v (HamiltonianEvolution H s) - evaluate v 1
  let g (s : ℝ) := evaluate v (HamiltonianEvolution H s * ((-Complex.I) • H))
  have hd (s : ℝ) : HasDerivAt f (g s) s := (velocity H v s).sub_const _
  rw [map_sub]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := f) (f' := g) (a := 0) (b := δ)
    (B := fun s => s * speed H v) (B' := fun _ => speed H v)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (by simp [f,HamiltonianEvolution])
    (fun s => by simpa using (hasDerivAt_id' s).mul_const (speed H v))
    (fun s _ => velocity_bound hh v s) ⟨ht,le_rfl⟩

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
