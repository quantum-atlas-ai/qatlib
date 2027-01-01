/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Readout.Theorem13
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Label by label invariance under a change of preparation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Fourier

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped Matrix
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Papers.AmpEstBrass00.MainResults.Readout
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open scoped Matrix.Norms.L2Operator

variable {M : ℕ}


variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {A : Matrix I I ℂ} {B : Matrix J J ℂ}

/-- The entire distribution of counter labels depends only on the marked
Born probability. The two data spaces need not even have the same size. -/
theorem same_labels (hM : 0 < M) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (hB : B ∈ Matrix.unitaryGroup J ℂ) (i : I) (j : J) (S : Finset I) (T : Finset J)
    (he : MeasureProb (preparedAAState A i) S = MeasureProb (preparedAAState B j) T)
    (z : Fin M) :
    (law hM hA i S).prob z = (law hM hB j T).prob z := by
  rcases eq_or_ne M 1 with rfl|hne
  · have hx (p : FinDist (Fin 1)) : p.prob z = 1 := by
      simpa only [Finset.univ_unique,Finset.sum_singleton,Subsingleton.elim default z] using
        p.sum_one
    exact (hx _).trans (hx _).symm
  have hm : 2 ≤ M := by omega
  rw [same hm,same hm]
  let a := MeasureProb (preparedAAState A i) S
  have hl : 0 ≤ a := measureProb_nonneg _ _
  have hu : a ≤ 1 := measureProb_le_one ((prepared_aa_reflection_and_access A i S hA).2.1) _
  rcases hl.eq_or_lt with hz|hp
  · rw [aeLaw_zero_mass M hm A i S hA hz.symm z,
      aeLaw_zero_mass M hm B j T hB (he.symm.trans hz.symm) z]
  rcases hu.eq_or_lt with ho|hq
  · rw [aeLaw_one_mass M hm A i S hA ho z,
      aeLaw_one_mass M hm B j T hB (he.symm.trans ho) z]
  let θ := Real.arcsin (sqrt a)
  have hs : sqrt a < 1 := by simpa using Real.sqrt_lt_sqrt hl hq
  have hθ : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos_of_pos hp)
  have hπ : θ < pi/2 := Real.arcsin_lt_pi_div_two.mpr hs
  have ha : a = (Real.sin θ)^2 := by
    unfold θ
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) hs.le,Real.sq_sqrt hl]
  rw [prepared_ae_two_phase_distribution M hm A i S hA θ hθ hπ ha z,
    prepared_ae_two_phase_distribution M hm B j T hB θ hθ hπ (he.symm.trans ha) z]

end Qatlib.Papers.AmpEstBrass00.MainResults.Fourier
