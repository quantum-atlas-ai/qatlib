/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetReadout
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetDeviation
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Born probability and the corrected vector remainder in Appendix A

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

/-- The initialized vector has unit Euclidean norm. -/
theorem initialized_norm (b : Fin E) {x : QState (Fin D)} (hx : Normalized x) :
    ‖toEuclidean_fromVec (insert D b *ᵥ x)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_toEuclidean_sq_eq_re_inner,inner_mulVec_left_rect,Matrix.mulVec_mulVec,
    insert_isometry,Matrix.one_mulVec,(normalized_iff_inner_self x).mp hx,
    Complex.one_re,one_pow]

/-- Even when the off-diagonal part is not a contraction, its initial velocity on
a state with a single occupied ancilla level is bounded by one. -/
theorem initial_speed {H : Joint D E} (hn : ‖H‖ ≤ 1) (b : Fin E) {x : QState (Fin D)}
    (hx : Normalized x) : speed (H - mainPart H) (insert D b *ᵥ x) ≤ 1 := by
  rw [speed,Matrix.mulVec_mulVec,off_input,←Matrix.mulVec_mulVec]
  refine (l2_norm_mulVec_fromVec_le _ _).trans ?_
  rw [initialized_norm b hx,mul_one]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (outside_bound D b)).trans hn)

/-- The non-blank measurement probability is exactly the projected displacement squared. -/
theorem leak_identity (A : Joint D E) (b : Fin E) (x : QState (Fin D)) :
    ProjectiveBranchMass (stays D b) false (A *ᵥ (insert D b *ᵥ x)) =
    ‖toEuclidean_fromVec ((1 - stays D b) *ᵥ ((A - 1) *ᵥ (insert D b *ᵥ x)))‖^2 := by
  have hf : (A - 1) *ᵥ (insert D b *ᵥ x) = A *ᵥ (insert D b *ᵥ x) - insert D b *ᵥ x := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
  have he : (1 - stays D b) *ᵥ (insert D b *ᵥ x) = 0 := by
    rw [Matrix.mulVec_mulVec,blank_zero,Matrix.zero_mulVec]
  rw [hf,Matrix.mulVec_sub,he,sub_zero,
    norm_toEuclidean_fromVec_sq]
  rfl

/-- Escape from the initial sector is bounded by the square of the first-order
coefficient, without any orthogonality assumption on the higher-order error. -/
theorem leakage {J : Joint D E} (hj : J.IsHermitian) (b : Fin E) (x : QState (Fin D))
    (ht : 0 ≤ δ) :
    let v := insert D b *ᵥ x
    ProjectiveBranchMass (stays D b) false (HamiltonianEvolution J δ *ᵥ v) ≤
      (δ * speed J v)^2 := by
  dsimp only
  rw [leak_identity]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (l2_norm_mulVec_fromVec_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (outside_bound D b)).trans (displacement hj _ ht))

/-- A simultaneous all-time replacement for the proof of (118) and the following
probability estimate. It retains the stated order of both bounds. -/
theorem repaired [NeZero E] {H : Joint D E} (hh : H.IsHermitian) (hn : ‖H‖ ≤ 1)
    (b : Fin E) {x : QState (Fin D)} (hx : Normalized x) (ht : 0 ≤ δ) :
    let v := insert D b *ᵥ x
    let J := H - mainPart H
    ‖deviation J v δ‖ ≤ δ^2 ∧
    ProjectiveBranchMass (stays D b) false (HamiltonianEvolution J δ *ᵥ v) ≤ δ^2 := by
  intro v J
  have hj : J.IsHermitian := hh.sub (main_hermitian hh)
  have hs : speed J v ≤ 1 := initial_speed hn b hx
  constructor
  · have hb : ‖J‖ ≤ 2 := (uniform_bound H).trans (by linarith only [hn])
    refine (deviation_bound hj v ht).trans ?_
    have he : ‖J‖ * speed J v ≤ 2 :=
      (mul_le_of_le_one_right (norm_nonneg _) hs).trans hb
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ δ^2/2)).trans_eq (by ring)
  · refine (leakage hj b x ht).trans ?_
    exact pow_le_pow_left₀ (mul_nonneg ht (norm_nonneg _))
      (mul_le_of_le_one_right ht hs) _

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
