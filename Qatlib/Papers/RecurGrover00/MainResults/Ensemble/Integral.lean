/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Pair.Exact
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

@[expose] public section

/-!
# Expectation over an arbitrary distribution of fresh initial states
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M L : Type} [Fintype M] [Fintype L] [DecidableEq M] [DecidableEq L]

/-- A bounded measurable chance variable has a well-defined mean. -/
theorem integrable {f : Ω → ℝ} (hf : Measurable f) (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun i => by
      rw [Real.norm_of_nonneg (h i).1]; exact (h i).2)

/-- The mean of the marginal probabilities is again a probability. -/
theorem integral_range {f : Ω → ℝ} (hf : Integrable f μ)
    (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    (∫ i, f i ∂μ) ∈ Set.Icc (0:ℝ) 1 := by
  have he : (∫ i, f i ∂μ) ≤ ∫ _ : Ω, (1:ℝ) ∂μ :=
    integral_mono hf (integrable_const _) (fun i => (h i).2)
  exact ⟨integral_nonneg (fun i => (h i).1),by simpa using he⟩

/-- Probability of a marked result after drawing the initial state anew. -/
def trial (μ : Measure Ω) (p : Ω → ℕ → ℝ) (t : ℕ) : ℝ := ∫ i, p i t ∂μ

omit [IsProbabilityMeasure μ] in
/-- Taking the expectation commutes with the state-independent random gap. -/
theorem commute (p : Ω → ℕ → ℝ) (hp : ∀ n, Integrable (fun i => p i n) μ)
    (d : ℝ) (t : ℕ) :
    Integrable (fun i => second d (p i) t) μ ∧
    (∫ i, second d (p i) t ∂μ) = second d (trial μ p) t := by
  unfold second mix trial
  exact ⟨((hp _).const_mul _).add ((hp _).const_mul _),by
    rw [integral_add ((hp _).const_mul _) ((hp _).const_mul _),
      integral_const_mul,integral_const_mul]⟩

end Qatlib.Papers.RecurGrover00.MainResults.Ensemble
