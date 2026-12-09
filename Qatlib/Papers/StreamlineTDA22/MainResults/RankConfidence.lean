/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StreamlineTDA22.MainResults.Confidence
public import Qatlib.Papers.StreamlineTDA22.MainResults.RankAmplitude
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Confidence for measured normalized-projector amplitudes

The independent repetitions of [StreamlineTDA22], Theorem 1 use the
actual BHMT output law of a fixed unitary preparation. Its universal
success mass is above two thirds, so the median construction can be
applied directly to the scaled projector readout.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- Repeating the actual measured projector estimator independently and
taking the median gives the requested failure probability. One repetition
uses exactly `M - 1` mark instructions. -/
theorem rank_ae_confident {I : Type} [Fintype I] [DecidableEq I]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : ℕ) (hM : 2 ≤ M) (A : Matrix I I ℂ) (j : I) (S : Finset I)
    (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (P : Submodule ℂ E) [P.HasOrthogonalProjection] (T : E →L[ℂ] E) (ψ ψapprox : E)
    {α δ η : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hunit : ‖ψapprox‖ = 1) (hstate : ‖ψapprox - ψ‖ ≤ δ / 4)
    (hcorner : ‖(α : ℂ) • T - P.starProjection‖ ≤ δ / 4)
    (hmeasured : Real.sqrt (MeasureProb (preparedAAState A j) S) = ‖T ψapprox‖)
    (hprecision : 3 * (Real.pi / (M : ℝ)) ≤ δ / (2 * α)) :
    QueryCount (countedAECircuit M A j) = M - 1 ∧
      (aeLaw M A j S hA hM).probEvent
        (fun ω : Fin (2 * repeatPairs η + 1) → Fin M =>
          δ < |sortedBlockMedian (repeatPairs η)
            (fun i => α * Real.sqrt (aeEstimate M (ω i))) - ‖P.starProjection ψ‖|) ≤ η := by
  let p := aeLaw M A j S hA hM
  let estimate (z : Fin M) := α * Real.sqrt (aeEstimate M z)
  let target := ‖P.starProjection ψ‖
  obtain ⟨hcount, hgood⟩ := rank_ae_scaled M hM A j S hA P T ψ ψapprox hα hunit
    hstate hcorner hmeasured hprecision
  have hpi : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hmass : (2 / 3 : ℝ) ≤ 8 / Real.pi ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    linarith
  have hp : (2 / 3 : ℝ) ≤ mass p (fun z => |estimate z - target| ≤ δ) :=
    hmass.trans hgood
  have hfail : mass p (fun z => δ < |estimate z - target|) ≤ 1 / 3 := by
    have hc := mass_complement p (fun z => |estimate z - target| ≤ δ)
    simp only [not_le] at hc
    linarith
  exact ⟨hcount, median_confidence p estimate target δ η hδ hη hfail⟩

end Qatlib.Papers.StreamlineTDA22.MainResults
