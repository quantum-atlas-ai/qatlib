/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Law
public import Qatlib.Papers.QCounting98.MainResults.NonSelectiveMeasurement

@[expose] public section

/-!
# The optional discarded measurement in Step 3 preserves the measured clock distribution
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Count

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
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {P : ℕ}

open Qatlib.Papers.QCounting98.MainResults.NonSelectiveMeasurement

/-- Positive Fourier amplitude of a slice of the state just before the clock transform. -/
theorem slice_action (ψ : QState (Fin P × I)) (z : Fin P) (i : I) :
    ApplyGate (TensorGate (QFTMatrix P) (1 : Matrix I I ℂ)) ψ (z, i) =
      ∑ m, QFTMatrix P z m * ψ (m, i) := by
  simp [ApplyGate, Matrix.mulVec, dotProduct, TensorGate, Matrix.one_apply, Fintype.sum_prod_type]

/-- In any unitary measurement basis, the joint Born masses summed over the discarded
search result give exactly the clock distribution of the actual word without Step 3. -/
theorem discard_data {B : Matrix (Fin P) (Fin P) ℂ} {A : Matrix I I ℂ}
    (hB : B ∈ Matrix.unitaryGroup (Fin P) ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (b : Fin P) (j : I) (F : I → Bool) (hb : ApplyGate B (Ket b) = Uniform (Fin P))
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (z : Fin P) :
    (∑ k, ‖∑ i, U k i * (∑ m, QFTMatrix P z m * beforeFourier P A j F (m, i))‖ ^ 2) =
      (clock hB hA b j F).prob z := by
  rw [clock_row hB hA b j F hb]
  simp_rw [slice_action]
  simpa only [MeasureProb, BornProb, sum_product, sum_singleton] using
    nonselective_before_phase_gate U hU (QFTMatrix P)
      (fun p : I × Fin P => beforeFourier P A j F (p.2, p.1)) {z}

/-- Summation can equivalently start with the data-register measurement at Step 3. -/
theorem measure_first {B : Matrix (Fin P) (Fin P) ℂ} {A : Matrix I I ℂ}
    (hB : B ∈ Matrix.unitaryGroup (Fin P) ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (b : Fin P) (j : I) (F : I → Bool) (hb : ApplyGate B (Ket b) = Uniform (Fin P))
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (z : Fin P) :
    (∑ k, ‖∑ m, QFTMatrix P z m * (∑ i, U k i * beforeFourier P A j F (m, i))‖ ^ 2) =
      (clock hB hA b j F).prob z := by
  rw [← discard_data hB hA b j F hb U hU z]
  apply sum_congr rfl
  intro k _
  simp only [mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (QFTMatrix P z _) (U k _)]

end Qatlib.Papers.QCounting98.MainResults.Count
