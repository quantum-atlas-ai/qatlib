/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Search.Evaluations

@[expose] public section

/-!
# Two-sided expected evaluation count for search on any nonempty finite domain
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Search

open Matrix Filter
open Real (sqrt)
open scoped ENNReal Topology
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Papers.AmpEstBrass00.MainResults.SourceBounds
open Qatlib.Papers.QCounting98.MainResults.ActualCounting

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

/-- Expected number of evaluations, including both measured-candidate tests and
the calls implementing the intervening phase marks. -/
def evaluations (F : X → Bool) : ℝ≥0∞ :=
  sourceStopLedgerExpectation (uniformGate X) (uniform_unitary X) (seed X) (sourceMarked F) ledger2

/-- The nonempty source instance has a normalized stopping law, valid outputs, and
the stated square-root order for the number of Boolean evaluations. -/
theorem corollary1 (F : X → Bool) (hp : 0 < (sourceMarked F).card) :
    let n := Fintype.card X
    let t := (sourceMarked F).card
    let h := uniform_unitary X
    let S := sourceMarked F
    let j := seed X
    (∑' k, sourceStopMass (uniformGate X) h j S k) = 1 ∧
    Tendsto (sourceSurvival (uniformGate X) h j S) atTop (𝓝 0) ∧
    ENNReal.ofReal (sqrt ((n : ℝ) / t) / 3) ≤ evaluations F ∧
    evaluations F ≤ ENNReal.ofReal (400 * sqrt ((n : ℝ) / t)) ∧
    ∀ fuel out, out ∈ (sourceQSearchLoop (uniformGate X) h j S fuel 0).support →
      ∀ y, out.1 = some y → F y = true := by
  intro n t h S j
  let a := MeasureProb (preparedAAState (uniformGate X) j) S
  have hn : 0 < n := Fintype.card_pos
  have ht : 0 < t := hp
  have ha : a = (t : ℝ) / n := uniform_probability F
  have hpos : 0 < a := by rw [ha]; positivity
  have he : sqrt ((n : ℝ) / t) = (sqrt a)⁻¹ := by
    rw [ha, ← Real.sqrt_inv, inv_div]
  obtain ⟨_, _, hs, _, hh⟩ := theorem3 (uniformGate X) h j S
  obtain ⟨hl, hlow, hmid, hhi, hout⟩ := hh hpos
  refine ⟨?_, hl, ?_, ?_, ?_⟩
  · rwa [ite_eq_right hpos.ne'] at hs
  · rw [he, show (sqrt a)⁻¹ / 3 = 1 / (3 * sqrt a) by ring]
    exact hlow
  · rw [he, ← div_eq_mul_inv]
    exact hmid.trans hhi
  intro fuel out hmem y hy
  exact (Finset.mem_filter.mp (hout fuel out hmem y hy)).2

/-- On an empty marked set, every finite stage is reached. The algorithm runs
forever and has infinite evaluation cost. -/
theorem empty (F : X → Bool) (hz : (sourceMarked F).card = 0) :
    let h := uniform_unitary X
    let S := sourceMarked F
    let j := seed X
    (∀ k, sourceSurvival (uniformGate X) h j S k = 1 ∧
      sourceStopMass (uniformGate X) h j S k = 0) ∧ evaluations F = ∞ := by
  intro h S j
  have ha : MeasureProb (preparedAAState (uniformGate X) j) S = 0 :=
    (uniform_probability F).trans (by rw [hz]; simp)
  obtain ⟨hw, _, he⟩ := zero_input (uniformGate X) h j S ha
  exact ⟨hw, he⟩

end Qatlib.Papers.QCounting98.MainResults.Search
