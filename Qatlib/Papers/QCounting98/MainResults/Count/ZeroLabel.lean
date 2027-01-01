/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Law

@[expose] public section

/-!
# The zero-label amplitude is a time average for the printed positive Fourier transform
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Count

open Matrix
open Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {I : Type} [Fintype I] [DecidableEq I] {P : ℕ}

/-- Apply an arbitrary controlled iterate to the uniform clock, then the
paper's Fourier transform. This is also defined for a nonstandard iterate. -/
def positiveState (P : ℕ) (U : Matrix I I ℂ) (ψ : QState I) : QState (Fin P × I) :=
  ApplyGate (TensorGate (QFTMatrix P) (1 : Matrix I I ℂ))
    (ApplyGate (ControlledPowers U P) (TensorState (Uniform (Fin P)) ψ))

/-- Before the Fourier transform each clock block has the same scalar
normalization, even if the data amplitudes oscillate. -/
theorem power_block (U : Matrix I I ℂ) (ψ : QState I) (m : Fin P) (i : I) :
    ApplyGate (ControlledPowers U P) (TensorState (Uniform (Fin P)) ψ) (m, i) =
      (Real.sqrt P : ℂ)⁻¹ * ApplyGate (U ^ m.val) ψ i := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, TensorState,
    ControlledPowers, Matrix.of_apply, Uniform, Fintype.card_fin]
  rw [Finset.sum_eq_single m]
  · simp only [ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- The zero clock entry averages the iterates without a phase weight. -/
theorem zero_label [NeZero P] (U : Matrix I I ℂ) (ψ : QState I) (i : I) :
    positiveState P U ψ (0, i) =
      (P : ℂ)⁻¹ * ∑ m : Fin P, ApplyGate (U ^ m.val) ψ i := by
  rw [positiveState, ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [TensorGate, Matrix.kronecker_apply, Matrix.one_apply, qftMatrix_apply, Fin.val_zero,
    Nat.cast_zero, zero_mul, _root_.zpow_zero, mul_one, power_block]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, mul_one, ← mul_assoc, inv_sqrt_mul_inv_sqrt (NeZero.pos P)]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Legal unitary input gives a normalized joint state. -/
theorem positive_normalized (hp : 0 < P) {U : Matrix I I ℂ} {ψ : QState I}
    (hu : U ∈ unitaryGroup I ℂ) (hψ : Normalized ψ) : Normalized (positiveState P U ψ) := by
  exact normalized_applyGate (tensorGate_unitary (qftMatrix_unitary hp) (by simp))
    (normalized_applyGate (controlledPowers_unitary U hu)
      (normalized_tensorState (normalized_uniform (by simpa)) hψ))

end Qatlib.Papers.QCounting98.MainResults.Count
