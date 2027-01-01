/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic.Ledger
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expected total cost on each supported input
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

variable {Y : Type} [Fintype Y] [DecidableEq Y] {n : ℕ}


omit [Fintype Y] [DecidableEq Y] in
theorem ratio_lower (F : Y → Bool) (G : (Y → Bool) → Fin n → Y)
    (hg : 0 < (goodSeeds F G).card) : 1 ≤ sqrt (ratio F G) := by
  have ht : (goodSeeds F G).card ≤ n := by simpa using (goodSeeds F G).card_le_univ
  apply Real.one_le_sqrt.mpr
  unfold ratio
  rw [le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast ht

theorem readout_bound (w : Prices) {r : ℝ} (hr : 1 ≤ r) :
    (priceSum w:ℝ≥0∞) * ENNReal.ofReal (400*r) + (w.forwardG:ℝ≥0∞) ≤
      ENNReal.ofReal (401 * priceSum w * r) := by
  have hf : (w.forwardG:ℝ) ≤ priceSum w := by
    exact_mod_cast (show w.forwardG ≤ priceSum w by unfold priceSum; omega)
  have hh : 0 ≤ r := zero_le_one.trans hr
  have hp := hf.trans (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) _) hr)
  have he : (priceSum w:ℝ) * (400*r) + w.forwardG ≤ 401 * priceSum w * r := by
    linarith only [hp]
  have hz := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at hz
  exact hz

theorem instance_bound (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y)
    (w : Prices) (hg : 0 < (goodSeeds F G).card) :
    instanceTime hn F G w ≤ ENNReal.ofReal (401 * priceSum w * sqrt (ratio F G)) := by
  have hp := marked_seed_mass hn F G hg
  have hm := (sourceStopLedgerExpectation_le (QFTMatrix n)
    (qftMatrix_unitary hn) ⟨0,hn⟩ (goodSeeds F G) hp).2
  rw [prepared_qft_mark_mass,root_flip hn F G hg] at hm
  unfold instanceTime
  apply le_trans _ (readout_bound w (ratio_lower F G hg))
  exact add_le_add ((search_bound hn F G w).trans (mul_le_mul' le_rfl hm)) le_rfl

/-- This expectation uses the whole execution up to the first success,
not a fixed cutoff. The input distribution may have proper support. -/
def quantumTime (hn : 0 < n) (D : PMF (Y → Bool)) (G : (Y → Bool) → Fin n → Y)
    (w : Prices) :=
  ∑ F, D F * instanceTime hn F G w

theorem heuristic_time (hn : 0 < n) (D : PMF (Y → Bool)) (G : (Y → Bool) → Fin n → Y)
    (w : Prices) (h : classicalTime hn D G ≠ ⊤) :
    quantumTime hn D G w ≤
      ENNReal.ofReal (401 * priceSum w * sqrt (classicalTime hn D G).toReal) :=
  average_cost hn D G h (fun F => instanceTime hn F G w)
    (by positivity) (fun F => instance_bound hn F G w)

end Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic
