/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Charging each reached source round and the final heuristic evaluation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open BHMTQSearch HeuristicQSearchReceipt ActualRestartExpectation
open scoped ENNReal Topology
open Filter

variable {Y : Type} {n : ℕ}


/-- Weighted price of an actual source-round receipt. -/
def receiptPrice (F : Y → Bool) (G : (Y → Bool) → Fin n → Y) (w : Prices)
    (out : Option (Fin n) × ℕ × ℕ) : ℝ≥0∞ :=
  (totalCost w (makeReceipt F G out) : ℝ≥0∞)

theorem receipt_bound [Fintype Y] [DecidableEq Y] (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y)
    (w : Prices) (k : ℕ) :
    let p := sourceQSearchRound (QFTMatrix n) (qftMatrix_unitary hn)
      ⟨0,hn⟩ (goodSeeds F G) k
    expectation p (receiptPrice F G w) ≤
      (priceSum w : ℝ≥0∞) * expectation p ledger2 := by
  intro p
  rw [← Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_const_mul]
  apply ENNReal.tsum_le_tsum
  intro out
  by_cases h : out ∈ p.support
  · have hb := LedgerBridge.sourceRound_ratio (QFTMatrix n) (qftMatrix_unitary hn)
      ⟨0,hn⟩ (goodSeeds F G) k out h
    have hw := totalCost_le w (makeReceipt F G out) hb.1 hb.2
    apply mul_le_mul' le_rfl
    change (totalCost w (makeReceipt F G out):ℝ≥0∞) ≤
      (priceSum w:ℝ≥0∞) * (out.2.2:ℝ≥0∞)
    exact_mod_cast hw
  · simp [show p out = 0 by simpa [PMF.mem_support_iff] using h]

/-- Expected cost of search up to the first successful round. -/
def searchTime (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y)
    (w : Prices) :=
  sourceStopLedgerExpectation (QFTMatrix n) (qftMatrix_unitary hn)
    ⟨0,hn⟩ (goodSeeds F G) (receiptPrice F G w)

/-- An additional forward evaluation of G converts the returned seed to y. -/
def instanceTime (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y)
    (w : Prices) :=
  searchTime hn F G w + (w.forwardG:ℝ≥0∞)

theorem search_bound [Fintype Y] [DecidableEq Y] (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y)
    (w : Prices) :
    searchTime hn F G w ≤
      (priceSum w:ℝ≥0∞) * sourceStopLedgerExpectation (QFTMatrix n) (qftMatrix_unitary hn)
        ⟨0,hn⟩ (goodSeeds F G) ledger2 := by
  unfold searchTime sourceStopLedgerExpectation
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [mul_left_comm (priceSum w:ℝ≥0∞)]
  exact mul_le_mul' le_rfl (receipt_bound hn F G w (i+1))

theorem marked_seed_mass (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y)
    (hg : 0 < (goodSeeds F G).card) :
    0 < MeasureProb (preparedAAState (QFTMatrix n) ⟨0,hn⟩) (goodSeeds F G) := by
  rw [prepared_qft_mark_mass]
  exact div_pos (by exact_mod_cast hg) (by exact_mod_cast hn)

theorem root_flip (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y)
    (hg : 0 < (goodSeeds F G).card) :
    400 / sqrt (((goodSeeds F G).card:ℝ)/n) = 400 * sqrt (ratio F G) := by
  unfold ratio
  rw [Real.sqrt_div (by positivity),Real.sqrt_div (by positivity)]
  field_simp

end Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic
