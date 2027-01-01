/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.SourceBounds.Zero

@[expose] public section

/-!
# Complete stopping and cost statements for QSearch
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

/-- The literal positive-depth search with growth factor six fifths has
finite expected cost exactly when the initial marked weight is positive.
Both ledgers, the total stopping probability, and correctness refer to
the same search process. -/
theorem theorem3 (A : Matrix I I ℂ) (hA : A ∈ unitaryGroup I ℂ)
    (j : I) (S : Finset I) :
    let a := MeasureProb (preparedAAState A j) S
    let calls := sourceStopLedgerExpectation A hA j S ledger1
    let marks := sourceStopLedgerExpectation A hA j S ledger2
    (calls < ∞ ↔ 0 < a) ∧ (marks < ∞ ↔ 0 < a) ∧
    (∑' k, sourceStopMass A hA j S k) = (if a = 0 then 0 else 1) ∧
    (a = 0 → (∀ k, sourceSurvival A hA j S k = 1) ∧ calls = ∞ ∧ marks = ∞) ∧
    (0 < a → Tendsto (sourceSurvival A hA j S) atTop (𝓝 0) ∧
      ENNReal.ofReal (1 / (3 * sqrt a)) ≤ marks ∧ marks ≤ calls ∧
      calls ≤ ENNReal.ofReal (400 / sqrt a) ∧
      ∀ fuel out, out ∈ (sourceQSearchLoop A hA j S fuel 0).support →
        ∀ y, out.1 = some y → y ∈ S) := by
  intro a calls marks
  have hh := fun hp => source_search_stops_with_cost A hA j S hp
  have hn : 0 ≤ a := measureProb_nonneg _ _
  rcases hn.eq_or_lt with hz|hp
  · obtain ⟨hs,hc,hm⟩ := zero_input A hA j S hz.symm
    have he : ∀ k, sourceStopMass A hA j S k = 0 := fun k => (hs k).2
    refine ⟨?_,?_,?_,fun _ => ⟨fun k => (hs k).1,hc,hm⟩,hh⟩
    · rw [show calls = ∞ from hc,← hz]
      simp
    · rw [show marks = ∞ from hm,← hz]
      simp
    · rw [ite_eq_left hz.symm]
      simp only [he,tsum_zero]
  · have hc : calls < ∞ := (hh hp).2.2.2.1.trans_lt ENNReal.ofReal_lt_top
    have hm : marks < ∞ := (hh hp).2.2.1.trans_lt hc
    refine ⟨iff_of_true hc hp,iff_of_true hm hp,?_,fun h => (hp.ne' h).elim,hh⟩
    rw [ite_eq_right hp.ne']
    exact (sourceStopLaw A hA j S hp).tsum_coe

end Qatlib.Papers.AmpEstBrass00.MainResults.SourceBounds
