/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Slice
public import Qatlib.Papers.QCounting98.MainResults.Conditional.Weighted
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The observed address and the unnormalized probability outside the desired clock bins
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

variable {P : ℕ} {φ f : ℝ}
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N : ℕ}

/-- Exactly the undesirable labels, including wraparound through zero. -/
def outside (P : ℕ) (f : ℝ) := univ.filter (fun z : Fin P => ¬ near f z)

/-- Joint probability of the data outcome and an undesirable clock label.
This has not yet been divided by the probability of the data outcome. -/
def loss (P : ℕ) (U : Preparation N) (F : Fin N → Bool) (f : ℝ) (x : Fin N) :=
  MeasureProb (ApplyGate (QFTMatrix P) (wave P U F x)) (outside P f)

/-- Summing over all data outcomes is the actual discarded-measurement
law of the circuit, including the positive Fourier sign. -/
theorem total_loss (V : Preparation P) (U : Preparation N) (F : Fin N → Bool) (f : ℝ) :
    ∑ x, loss P U F f x = 1 - chance (sample V U F) (near f) := by
  have hrow (z : Fin P) :
      ∑ x, ‖ApplyGate (QFTMatrix P) (wave P U F x) z‖ ^ 2 = (sample V U F).prob z := by
    have hs := measure_first V.unitary U.unitary V.index U.index F V.prepares
      (1 : Matrix (Fin N) (Fin N) ℂ) (by simp) z
    simpa [ApplyGate, Matrix.mulVec, dotProduct, Matrix.one_apply, wave, sample] using hs
  unfold loss MeasureProb BornProb
  rw [sum_comm]
  simp_rw [hrow]
  have he := sum_filter_add_sum_filter_not univ (near f) (sample V U F).prob
  rw [(sample V U F).sum_one] at he
  unfold outside chance
  linarith

/-- Both search-register branches use less than the allowed loss even
before restricting the numerator to the observed branch. -/
theorem both (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (hP : 4 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N) (hp : 0 < (sourceMarked F).card) :
    let φ := phase N (sourceMarked F).card
    let e := ∑ x, loss P U F ((P:ℝ)*φ) x
    e < 2/5*meanSin P φ ∧ e < 2/5*(1-meanSin P φ) := by
  intro φ
  dsimp only
  rw [total_loss V U F, symmetric_event V U F (by omega) ht _
    (fun z => by unfold near; rw [fold_mirror])]
  exact weighted hP (phase_pos hp ht) (phase_range U.pos ht).2.1

end Qatlib.Papers.QCounting98.MainResults.Conditional
