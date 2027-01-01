/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Ensemble.Law
public import Qatlib.Papers.RecurGrover00.MainResults.Ensemble.Envelope

@[expose] public section

/-!
# The same unknown input law at each measurement and the fourfold comparison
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

/-- With fresh independent draws from any probability space, one of the two
marginal readouts reaches half of the mean of the true envelopes. Counting
both experiments gives the factor four. The unknown distribution does not
enter the choice of the integer clocks. -/
theorem fresh (μ : Measure Ω) [IsProbabilityMeasure μ] (β γ : ℝ)
    (η : QState (StateIndex M L)) (hη : Normalized η)
    (a : Ω → QState (StateIndex M L)) (ha : ∀ i, Normalized (a i))
    (hm : ∀ j, Measurable (fun i => a i j)) (t check : ℕ) :
    let d := clock β γ (mass (good η))
    let P := ∫ i, envelope β γ η (a i) ∂μ
    let p := trial μ (fun i => generalizedSuccess β γ η (a i))
    let q := chance d p t
    P/2 ≤ max (p t) (second d p t) ∧ max (p t) (second d p t) ≤ q ∧
      q ≤ 1 ∧ 1-q = (1-p t)*(1-second d p t) ∧
    (0 < P → HasSum (fun n : ℕ => (1-q)^n*q) 1 ∧
      expected q 2 ≤ 4/P ∧ expected q (allowance d t check) ≤ 2*allowance d t check/P ∧
      Tendsto (fun n : ℕ => (1-q)^n) atTop (𝓝 0)) := by
  intro d P p q
  have hh := Pair.range β γ (mass (good η))
  obtain ⟨hl,hr,hq,he⟩ := law (μ := μ) (fun i => generalizedSuccess β γ η (a i))
    (fun i => envelope β γ η (a i)) (readout_map β γ η a hm) (envelope_map β γ η a hm)
    hh.1 hh.2 (fun i => canonical β γ η (a i) hη (ha i)) t
  refine ⟨hl,hr,hq,he,fun hP => ?_⟩
  obtain ⟨_,h₁,h₂,h₃,_,h₄⟩ := four hP (hl.trans hr) hq
    (Nat.cast_nonneg (α := ℝ) (allowance d t check))
  exact ⟨h₁,h₂,h₃,h₄⟩

/-- An arbitrary dependence within the two measurements is harmless for
the factor-two success bound if both marginal laws are retained. With
joint Boolean outcome masses f₀₀, f₀₁, f₁₀ and f₁₁, the failure occurs
exactly on (false,false). -/
theorem coupled {f₀₀ f₀₁ f₁₀ f₁₁ P : ℝ}
    (h₀ : 0 ≤ f₀₀) (h₁ : 0 ≤ f₀₁) (h₂ : 0 ≤ f₁₀)
    (ht : f₀₀ + f₀₁ + f₁₀ + f₁₁ = 1)
    (hp : P/2 ≤ max (f₁₀+f₁₁) (f₀₁+f₁₁)) (hP : 0 < P) :
    P/2 ≤ 1-f₀₀ ∧ expected (1-f₀₀) 2 ≤ 4/P := by
  have hh := hp.trans (max_le (show f₁₀ + f₁₁ ≤ 1-f₀₀ by linarith)
    (show f₀₁ + f₁₁ ≤ 1-f₀₀ by linarith))
  exact ⟨hh,(four hP hh (by linarith) zero_le_one).2.2.1⟩

end Qatlib.Papers.RecurGrover00.MainResults.Ensemble
