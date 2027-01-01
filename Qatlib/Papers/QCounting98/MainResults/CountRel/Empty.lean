/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Program

@[expose] public section

/-!
# At zero marked count the source stopping condition never fires
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.CountRel

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N t c : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Papers.AmpEstBrass00.MainResults.Readout (same countLaw)

/-- Every single nonzero pilot label has zero mass in an empty database. -/
theorem empty_label {P : ℕ} (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (hP : 2 ≤ P) (he : (sourceMarked F).card = 0) (z : Fin P) (hz : z.val ≠ 0) :
    (sample V U F).prob z = 0 := by
  have ha : MeasureProb (preparedAAState (QFTMatrix N) ⟨0, U.pos⟩) (sourceMarked F) = 0 := by
    rw [prepared_qft_mark_mass, he, Nat.cast_zero, zero_div]
  rw [sample_eq, countLaw, same hP, aeLaw_zero_mass P hP _ _ _ _ ha]
  let y : Fin P := ⟨0, V.pos⟩
  have h : z ≠ y := fun h => hz (congrArg Fin.val h)
  have hk := (offgrid_phase_geometric_and_periodic P 0 z V.pos).2.2 y
  simp only [show y.val = 0 by rfl, Nat.cast_zero, zero_div] at hk
  rw [hk]
  simp [Qatlib.Foundations.PureStateMath.Ket, h]

private theorem no_vote {P : ℕ} (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (he : (sourceMarked F).card = 0) (hP : 2 ≤ P) (r : ℕ) :
    chance (batch (sample V U F) r) (fires r) = 0 := by
  unfold chance
  apply sum_eq_zero
  intro ω hω
  have h := fire_majority r ω (mem_filter.mp hω).2
  obtain ⟨k, hk⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) h)
  have hz : (ω k).val ≠ 0 := by
    have h₁ := (mem_filter.mp hk).2
    unfold sourceFold at h₁
    omega
  change ∏ k, (sample V U F).prob (ω k) = 0
  exact prod_eq_zero (mem_univ k) (empty_label V U F hP he (ω k) hz)

/-- No median can trigger an exit with positive probability, including after arbitrarily
many precision doublings. -/
theorem empty_fire (U : Preparation N) (F : Fin N → Bool)
    (he : (sourceMarked F).card = 0) (i : ℕ) : fire U F i = 0 := by
  exact no_vote (P := grid i) (walsh (i+2)) U F he (by have := grid_valid i; omega) (pairs N)

/-- On empty input the loop still runs at every finite stage, and no printed output
can satisfy the strict bound `|x-0| < 0/c`. -/
theorem empty_boundary (U : Preparation N) (F : Fin N → Bool)
    (he : (sourceMarked F).card = 0) (c : ℕ) :
    (∀ i, reach U F i = 1 ∧ stop U F i = 0) ∧
      ¬ ∃ x : ℝ, |x - (sourceMarked F).card| < ((sourceMarked F).card : ℝ) / c := by
  constructor
  · intro i
    simp [reach, stop, empty_fire U F he]
  rw [he, Nat.cast_zero, zero_div]
  exact fun ⟨x, h⟩ => not_lt.mpr (abs_nonneg _) h

end Qatlib.Papers.QCounting98.MainResults.CountRel
