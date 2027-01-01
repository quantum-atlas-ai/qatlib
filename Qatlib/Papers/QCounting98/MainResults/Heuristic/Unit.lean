/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Heuristic.Seeds
public import Qatlib.Papers.AmpEstBrass00.MainResults.SourceBounds.Search
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The pointwise order for the actual seed search when each access costs one
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Heuristic

open Filter
open Real (sqrt)
open scoped ENNReal Topology
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt
open Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic

variable {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open BHMTQSearch ActualRestartExpectation
open Qatlib.Papers.AmpEstBrass00.MainResults.SourceBounds

/-- Both directions of each reversible subroutine and each predicate use cost one. -/
def unitPrices : Prices := ⟨1, 1, 1, 1, 1, 1⟩

omit [Fintype X] [DecidableEq X] in
/-- With these prices even just the forward preparations cover the entire
second ledger. This holds also for the cost of unsuccessful prefixes. -/
theorem preparations_le (F : X → Bool) (G : (X → Bool) → R → X) :
    let n := Fintype.card R
    let hn : 0 < n := Fintype.card_pos
    let S := goodSeeds F (index G)
    sourceStopLedgerExpectation (QFTMatrix n) (qftMatrix_unitary hn) ⟨0,hn⟩ S ledger2 ≤
      instanceTime hn F (index G) unitPrices := by
  intro n hn S
  unfold instanceTime
  apply le_add_right
  unfold searchTime sourceStopLedgerExpectation
  refine ENNReal.tsum_le_tsum fun _ => mul_le_mul' le_rfl ?_
  refine ENNReal.tsum_le_tsum fun out => mul_le_mul' le_rfl ?_
  change (out.2.2 : ℝ≥0∞) ≤ (totalCost unitPrices (makeReceipt F (index G) out) : ℝ≥0∞)
  apply Nat.cast_le.mpr
  simp only [totalCost, unitPrices, one_mul, prepareForward, makeReceipt]
  omega

/-- The square-root order on p. 7 is pointwise in the input. The ledger
includes the final image of the successful seed. -/
theorem pointwise (F : X → Bool) (G : (X → Bool) → R → X)
    (hg : 0 < (goodSeeds F G).card) :
    let r := sqrt ((Fintype.card R : ℝ) / (goodSeeds F G).card)
    let t := instanceTime Fintype.card_pos F (index G) unitPrices
    ENNReal.ofReal (r / 3) ≤ t ∧ t ≤ ENNReal.ofReal (2406 * r) := by
  let n := Fintype.card R
  have hn : 0 < n := Fintype.card_pos
  have hp : 0 < (goodSeeds F (index G)).card := (hits F G).symm ▸ hg
  have ha := marked_seed_mass hn F (index G) hp
  have hl := ((theorem3 _ (qftMatrix_unitary hn) _ _).2.2.2.2 ha).2.1
  have hu := instance_bound hn F (index G) unitPrices hp
  intro r t
  constructor
  · apply le_trans _ (preparations_le F G)
    apply le_trans _ hl
    apply le_of_eq
    congr 1
    unfold r
    rw [prepared_qft_mark_mass, hits, Real.sqrt_div (by positivity),
      Real.sqrt_div (by positivity)]
    unfold n
    field_simp
  · unfold ratio at hu
    rw [hits] at hu
    rw [show 401 * (priceSum unitPrices : ℝ) = 2406 by norm_num [unitPrices, priceSum]] at hu
    exact hu

end Qatlib.Papers.QCounting98.MainResults.Heuristic
