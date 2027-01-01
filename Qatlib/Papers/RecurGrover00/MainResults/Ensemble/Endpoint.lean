/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Ensemble.Physical

@[expose] public section

/-!
# Zero success and fixed-time expectations under a fresh distribution
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Ensemble

open Word Modes Profile Component Pair
open Real (pi sqrt sin cos)
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
open Qatlib.Papers.GroverArbAmp98.MainResults.EnsembleTrials (pairSuccess product_law)
open Qatlib.Papers.GroverArbAmp98.MainResults.TrialCost (expected)
open MeasureTheory
open Filter (Tendsto atTop)
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]
variable {M L : Type} [Fintype M] [Fintype L] [DecidableEq M] [DecidableEq L]

/-- At a fixed time, the expected number of fresh experiments is the
reciprocal of the marginal readout, provided this marginal is positive. -/
theorem repeated (μ : Measure Ω) [IsProbabilityMeasure μ] (β γ : ℝ)
    (η : QState (StateIndex M L)) (hη : Normalized η)
    (a : Ω → QState (StateIndex M L)) (ha : ∀ i, Normalized (a i))
    (hm : ∀ j, Measurable (fun i => a i j)) (t : ℕ) :
    let p := trial μ (fun i => generalizedSuccess β γ η (a i)) t
    let P := ∫ i, envelope β γ η (a i) ∂μ
    0 ≤ p ∧ p ≤ P ∧
      (0 < p → expected p 1 = 1/p ∧ HasSum (fun j : ℕ => (1-p)^j * p) 1) := by
  intro p P
  choose A D φ hs he using fun i => canonical β γ η (a i) hη (ha i)
  have hu (i : Ω) := (Pair.interval (hs i) t).1
  have hi := integrable (μ := μ) (readout_map β γ η a hm t) hu
  have hb : Integrable (fun i => envelope β γ η (a i)) μ := by
    apply integrable (envelope_map β γ η a hm)
    intro i
    rw [he]
    obtain ⟨h₁,h₂,h₃,_⟩ := hs i
    exact ⟨by linarith,h₃⟩
  have hp := integral_range hi hu
  refine ⟨hp.1,integral_mono hi hb (fun i => (Pair.interval (hs i) t).2.trans_eq
    (he i).symm),fun h => ?_⟩
  have hj := geometric h hp.2 1
  exact ⟨hj.2.1,hj.1⟩

/-- If the mean envelope vanishes, every first and second clock experiment
fails almost surely and no repetition count can make it succeed. -/
theorem zero (μ : Measure Ω) [IsProbabilityMeasure μ] (β γ : ℝ)
    (η : QState (StateIndex M L)) (hη : Normalized η)
    (a : Ω → QState (StateIndex M L)) (ha : ∀ i, Normalized (a i))
    (hm : ∀ j, Measurable (fun i => a i j))
    (h : (∫ i, envelope β γ η (a i) ∂μ) = 0) (t n : ℕ) :
    let d := clock β γ (mass (good η))
    let p := trial μ (fun i => generalizedSuccess β γ η (a i))
    let q := chance d p t
    p t = 0 ∧ second d p t = 0 ∧ q = 0 ∧ (1-q)^n = 1 := by
  intro d p q
  have he (k : ℕ) : p k = 0 := by
    obtain ⟨hl,hr,_⟩ := repeated μ β γ η hη a ha hm k
    exact le_antisymm (hr.trans_eq h) hl
  unfold q chance
  simp [pairSuccess,second,mix,he]

end Qatlib.Papers.RecurGrover00.MainResults.Ensemble
