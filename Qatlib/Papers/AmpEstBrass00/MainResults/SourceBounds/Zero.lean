/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.OffGridQPE.SourceSearchCost

@[expose] public section

/-!
# Nontermination and infinite effort on an empty preparation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.SourceBounds

open scoped Classical
open Real (sqrt pi)

open Matrix Filter
open scoped ENNReal Topology
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Papers.AmpEstBrass00.OffGridQPE

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem step_floor (A : Matrix I I ℂ) (hA : A ∈ unitaryGroup I ℂ)
    (j : I) (S : Finset I) (k : ℕ) (L : Option I × ℕ × ℕ → ℝ≥0∞)
    (hl : L = ledger1 ∨ L = ledger2) :
    1 ≤ expectation (sourceQSearchRound A hA j S k) L := by
  rw [sourceQSearchRound,windowRound,expectation_bind,← expectation_const _ 1]
  apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
  intro st
  split_ifs
  · rcases hl with rfl|rfl <;> simp [expectation_pure,ledger1,ledger2]
  rw [expectation_bind,← expectation_const _ 1]
  apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
  intro i
  rw [expectation_bind,← expectation_const _ 1]
  apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
  intro out
  rcases hl with rfl|rfl <;>
    simp only [expectation_pure,ledger1,ledger2,Nat.one_le_cast] <;> omega

/-- With no initially marked amplitude every round is reached and both
expected access counts are infinite. -/
theorem zero_input (A : Matrix I I ℂ) (hA : A ∈ unitaryGroup I ℂ)
    (j : I) (S : Finset I) (hz : MeasureProb (preparedAAState A j) S = 0) :
    (∀ k, sourceSurvival A hA j S k = 1 ∧ sourceStopMass A hA j S k = 0) ∧
    sourceStopLedgerExpectation A hA j S ledger1 = ∞ ∧
    sourceStopLedgerExpectation A hA j S ledger2 = ∞ := by
  have h (L : Option I × ℕ × ℕ → ℝ≥0∞) (hl : L = ledger1 ∨ L = ledger2) :
      sourceStopLedgerExpectation A hA j S L = ∞ := by
    apply top_unique
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α:=ℕ) (one_ne_zero : (1:ℝ≥0∞) ≠ 0)]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [← sourceSurvival_eq_reachMass,sourceSurvival_eq_one_of_zero A hA j S hz,one_mul]
    exact step_floor A hA j S (k+1) L hl
  exact ⟨fun k => ⟨sourceSurvival_eq_one_of_zero A hA j S hz k,sourceStopMass_zero A hA j S hz k⟩,
    h _ (.inl rfl),h _ (.inr rfl)⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.SourceBounds
