/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetFailure
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetLeakage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The failed coefficient and surviving probability on one and the same evolution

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
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
variable {b : Fin E}


namespace ResetExample

/-- The explicit witness uses exactly the block deletion of Equation (115). -/
theorem deleted : model - mainPart model = off := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b <;> simp [off_entries,mainPart,h]

/-- Agreement of the Taylor and derivative formulations of the remainder. -/
theorem remainder_eq (x : QState (Fin 2)) (t : ℝ) :
    remainder t x = deviation off (seed *ᵥ x) t := by
  simp only [remainder,exponent,deviation,HamiltonianEvolution,neg_mul]
  rfl

/-- The witness defeats the smaller coefficient but retains a quadratic error
and satisfies the stronger first-velocity bound on the measured probability. -/
theorem same_input (ht : 0 < δ) (hs : δ ≤ 1/100) {x : QState (Fin 2)}
    (hx : Normalized x) :
    Real.exp δ - 1 - δ < ‖remainder δ x‖ ∧ ‖remainder δ x‖ ≤ δ^2 ∧
    ProjectiveBranchMass (stays 2 0) false (HamiltonianEvolution off δ *ᵥ (seed *ᵥ x)) ≤
      δ^2 * (8/9) := by
  have h := (repaired hermitian norm.le 0 hx ht.le).1
  rw [deleted] at h
  refine ⟨equation118 ht hs hx,by rw [remainder_eq]; exact h,?_⟩
  have ho : off.IsHermitian := symmetric
  have hl := leakage ho 0 x ht.le
  dsimp only [speed] at hl
  rw [mul_pow,(exact_weights hx).1] at hl
  exact hl

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
