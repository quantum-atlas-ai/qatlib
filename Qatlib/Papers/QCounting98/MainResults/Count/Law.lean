/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Resources
public import Qatlib.Papers.QCounting98.MainResults.Count.Mirror
public import Qatlib.Papers.AmpEstBrass00.MainResults.Readout.AnyGrid

@[expose] public section

/-!
# Born distribution of the positive-sign Count word on every positive grid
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

/-- The law of the clock register measured after executing the entire bit-query circuit. -/
def clock {B : Matrix (Fin P) (Fin P) ℂ} {A : Matrix I I ℂ}
    (hB : B ∈ Matrix.unitaryGroup (Fin P) ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (b : Fin P) (j : I) (F : I → Bool) : FinDist (Fin P) where
  prob z := MeasureProb (Run (workspaceBitOracle F) (word B A j) (Ket ((j, false), b)))
    (univ.filter (fun p => p.2 = z))
  nonneg _ := measureProb_nonneg _ _
  sum_one := by
    have hn := normalized B A b j F hB hA
    unfold Normalized at hn
    simp only [MeasureProb, sum_filter, BornProb]
    rw [sum_comm]
    simpa using hn

omit [DecidableEq I] in
/-- Reading the real clock ignores the response wire, which has been restored to zero. -/
theorem wired_label (ψ : QState (Fin P × I)) (z : Fin P) :
    MeasureProb (wired ψ) (univ.filter (fun p => p.2 = z)) =
      ∑ i, ‖ψ (z, i)‖ ^ 2 := by
  simp [MeasureProb, sum_filter, BornProb, Fintype.sum_prod_type, wired, relabelState,
    aeStandardLabels, phaseFlagEmbed]

/-- Label probabilities are exactly the marginal of the source state, without postselection. -/
theorem clock_row {B : Matrix (Fin P) (Fin P) ℂ} {A : Matrix I I ℂ}
    (hB : B ∈ Matrix.unitaryGroup (Fin P) ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (b : Fin P) (j : I) (F : I → Bool) (hb : ApplyGate B (Ket b) = Uniform (Fin P))
    (z : Fin P) :
    (clock hB hA b j F).prob z = ∑ i, ‖ApplyGate
      (TensorGate (QFTMatrix P) (1 : Matrix I I ℂ)) (beforeFourier P A j F) (z, i)‖ ^ 2 := by
  simp only [clock, run_word B A b j F hb, wired_label]

/-- The positive Fourier sign reverses the raw label of the amplitude-estimation law.
This includes the degenerate one-dimensional grid. -/
theorem clock_probability {B : Matrix (Fin P) (Fin P) ℂ} {A : Matrix I I ℂ}
    (hB : B ∈ Matrix.unitaryGroup (Fin P) ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (b : Fin P) (j : I) (F : I → Bool) (hb : ApplyGate B (Ket b) = Uniform (Fin P))
    (z : Fin P) (hP : 0 < P) :
    (clock hB hA b j F).prob z =
      (Qatlib.Papers.AmpEstBrass00.MainResults.Readout.law hP hA j (sourceMarked F)).prob
        (mirror z) := by
  rw [clock_row hB hA b j F hb]
  simp_rw [positive_row]
  simp only [Qatlib.Papers.AmpEstBrass00.MainResults.Readout.law,
    Qatlib.Papers.AmpEstBrass00.MainResults.Readout.state,
    Qatlib.Papers.AmpEstBrass00.MainResults.Readout.input, countedAE_output]
  have hu : Uniform (Fin P) = fun _ => (Real.sqrt (P : ℝ) : ℂ)⁻¹ := by
    unfold Uniform
    rw [Fintype.card_fin]
  simp [MeasureProb, sum_filter, BornProb, Fintype.sum_prod_type, phaseFlagEmbed,
    beforeFourier, qpeOutput, hu, ApplyGate]

end Qatlib.Papers.QCounting98.MainResults.Count
