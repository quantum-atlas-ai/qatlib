/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Initialization.Word

@[expose] public section

/-!
# The literal Walsh input places half its mass in the wrong eigenphase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Initialization

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath.Reflection
open Finset
open scoped Classical
open Qatlib.Papers.QCounting98.MainResults.Count

private theorem eigen_false :
    ApplyGate iterate (Ket false) = Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ)) •
      (Ket false : QState Bool) := by
  funext b
  cases b <;> simp [iterate, preparedAAIterate, preparedMark, ReflectionAbout, outerProduct,
    sourceMarked, noMarks, Projector, ApplyGate, Matrix.mulVec, dotProduct,
    Qatlib.Foundations.PureStateMath.Ket, Matrix.one_apply, Matrix.mul_apply]
  norm_num

private theorem eigen_true :
    ApplyGate iterate (Ket true) = Complex.exp (2 * Real.pi * Complex.I * (1/2 : ℝ)) •
      (Ket true : QState Bool) := by
  have h : (2 * Real.pi * Complex.I * (1/2 : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]
  funext b
  cases b <;> simp [iterate, preparedAAIterate, preparedMark, ReflectionAbout, outerProduct,
    sourceMarked, noMarks, Projector, ApplyGate, Matrix.mulVec, dotProduct,
    Qatlib.Foundations.PureStateMath.Ket, Matrix.one_apply, Matrix.mul_apply]

private theorem off_half (z : Fin 4) :
    qpeKernel 4 (1/2) z = Ket (2 : Fin 4) z := by
  have h := (offgrid_phase_geometric_and_periodic 4 0 z (by decide)).2.2 2
  norm_num at h
  exact h

private theorem off_zero (z : Fin 4) :
    qpeKernel 4 0 z = Ket (0 : Fin 4) z := by
  simpa using (offgrid_phase_geometric_and_periodic 4 0 z (by decide)).2.2 0

/-- In the unmodified initial state, the two data labels are eigenvectors of distinct
phases. The unitary diagonalizes them into two distinct clock labels. -/
theorem separated (z : Fin 4) (b : Bool) :
    qpeOutput 4 iterate Plus (z, b) =
      Plus b * (if b then Ket (2 : Fin 4) z else Ket (0 : Fin 4) z) := by
  have hp : Plus = ∑ i : Bool, Plus i • (Ket i : QState Bool) := by
    funext i
    cases i <;> simp [Qatlib.Foundations.PureStateMath.Ket]
  conv_lhs => rw [hp, qpeOutput_sum]
  simp only [Fintype.sum_bool, qpeOutput_eigen 4 iterate _ 0 eigen_false,
    qpeOutput_eigen 4 iterate _ (1/2) eigen_true, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, TensorState, off_half, off_zero]
  cases b <;> simp [Qatlib.Foundations.PureStateMath.Ket]

/-- The probability of clock label two is exactly one half. -/
theorem half_at_two :
    MeasureProb (Run (workspaceBitOracle noMarks) unchanged (Ket ((false, false), 0)))
      (univ.filter (fun x => x.2 = 2)) = 1 / 2 := by
  rw [probability, show mirror (2 : Fin 4) = 2 by decide]
  simp only [Fintype.sum_bool, separated]
  have h : ‖Plus true‖^2 = 1 / 2 := by
    have he : Plus true = Plus false := by simp [Plus, Hadamard]
    have hn := normalized_plus
    rw [Normalized, Fintype.sum_bool, ← he] at hn
    linarith
  simp [Qatlib.Foundations.PureStateMath.Ket, h]

end Qatlib.Papers.QCounting98.MainResults.Initialization
