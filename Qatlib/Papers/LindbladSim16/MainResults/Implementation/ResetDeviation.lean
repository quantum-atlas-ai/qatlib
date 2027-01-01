/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second-order vector estimate from the exact speed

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

/-- Error of the first-order approximation, including its complex phase. -/
def deviation (H : Matrix I I ℂ) (v : QState I) (t : ℝ) :=
  evaluate v (HamiltonianEvolution H t - (1 + (-Complex.I * (t:ℂ)) • H))

/-- The derivative of the error is a displacement of the initial velocity vector. -/
theorem deviation_velocity (H : Matrix I I ℂ) (v : QState I) (t : ℝ) :
    HasDerivAt (deviation H v)
      (evaluate (((-Complex.I) • H) *ᵥ v) (HamiltonianEvolution H t - 1)) t := by
  let K := (-Complex.I) • H
  have hs (s : ℝ) : (-Complex.I * (s:ℂ)) • H = s • K := by
    dsimp only [K]
    rw [←Complex.coe_smul,smul_smul,mul_comm]
  have he : deviation H v = fun s =>
      evaluate v (HamiltonianEvolution H s) - (evaluate v 1 + s • evaluate v K) := by
    funext s
    rw [deviation,hs,map_sub,map_add,map_smul]
  have ha : HasDerivAt (fun s : ℝ => evaluate v 1 + s • evaluate v K) (evaluate v K) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (evaluate v K)).const_add
      (evaluate v 1)
  rw [he]
  convert! (velocity H v t).sub ha using 1
  rw [←map_sub]
  change toEuclidean_fromVec ((_ - 1) *ᵥ (K *ᵥ v)) =
    toEuclidean_fromVec ((_ * K - K) *ᵥ v)
  rw [Matrix.mulVec_mulVec,sub_mul,Matrix.one_mul]

/-- An integrated quadratic estimate valid for any input and every positive step. -/
theorem second_order {H : Matrix I I ℂ} (hh : H.IsHermitian) (v : QState I) (ht : 0 ≤ δ) :
    ‖deviation H v δ‖ ≤ δ^2 / 2 * speed H (((-Complex.I) • H) *ᵥ v) := by
  let w := ((-Complex.I) • H) *ᵥ v
  have hd := deviation_velocity H v
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := deviation H v) (f' := fun s => evaluate w (HamiltonianEvolution H s - 1))
    (a := 0) (b := δ) (B := fun s => s^2 / 2 * speed H w) (B' := fun s => s * speed H w)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (by simp [deviation,HamiltonianEvolution])
    ?_ (fun s hs => displacement hh w hs.1) ⟨ht,le_rfl⟩
  intro s
  convert! ((hasDerivAt_id' s).pow 2).mul_const (speed H w / 2) using 1
  · ext u
    dsimp only [Pi.pow_apply]
    ring
  · ring

/-- A version requiring just the norm of the first velocity and a global norm bound. -/
theorem deviation_bound {H : Matrix I I ℂ} (hh : H.IsHermitian) (v : QState I) (ht : 0 ≤ δ) :
    ‖deviation H v δ‖ ≤ δ^2 / 2 * (‖H‖ * speed H v) := by
  refine (second_order hh v ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (l2_norm_mulVec_fromVec_le _ _).trans_eq ?_
  rw [Matrix.smul_mulVec]
  change ‖H‖ * ‖(-Complex.I) • toEuclidean_fromVec (H *ᵥ v)‖ = _
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul,speed]

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
