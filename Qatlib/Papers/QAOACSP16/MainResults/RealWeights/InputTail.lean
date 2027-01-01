/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Independent
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A high-probability set of original inputs after random rounding

A failure bound on the integrated finite experiment yields a
bound on inputs where the conditional failure probability is
large. The conditioning cost is a factor of one over the allowed
conditional failure probability.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Mixture

open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {Ω X : Type} [MeasurableSpace Ω] [Fintype X] {m : ℕ} {δ ε : ℝ}

/-- Event probabilities do not exceed one. -/
theorem mass_le (L : FinDist X) (E : X → Prop) [DecidablePred E] : eventMass L E ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset E Finset.univ)
    (fun x _ _ => L.nonneg x)).trans_eq L.sum_one

/-- Markov's inequality for conditional success expressed under
the original probability measure. -/
theorem conditional_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (h : Measurable f) (hi : Integrable f μ) (hu : ∀ x, f x ≤ 1) (hε : 0 < ε)
    (he : 1-δ ≤ ∫ x, f x ∂μ) :
    1-δ/ε ≤ μ.real {x | 1-ε ≤ f x} := by
  have hm := mul_meas_ge_le_integral_of_nonneg (f := fun x => 1 - f x)
    (ae_of_all μ fun x => sub_nonneg.mpr (hu x)) ((integrable_const 1).sub hi) ε
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at hm
  have hbad : μ.real {x | ε ≤ 1-f x} ≤ δ/ε :=
    (le_div_iff₀' hε).mpr (hm.trans (by linarith only [he]))
  have hb : MeasurableSet {x | ε ≤ 1-f x} :=
    measurableSet_le measurable_const (measurable_const.sub h)
  refine (sub_le_sub_left hbad 1).trans ?_
  rw [← probReal_compl_eq_one_sub hb]
  refine measureReal_mono ?_
  intro x hx
  change ¬ ε ≤ 1-f x at hx
  change 1-ε ≤ f x
  linarith

variable [DecidableEq X] (μ : Fin m → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
variable (p : Fin m → Ω → FinDist X) (hp : ∀ i, regular (p i))
variable (E : (Fin m → X) → Prop) [DecidablePred E]

/-- A good set of real inputs for an arbitrary event of the rounded variables. -/
theorem input_tail (hε : 0 < ε) (he : 1-δ ≤ eventMass (product μ p hp) E) :
    1-δ/ε ≤ (Measure.pi μ).real {w | 1-ε ≤ eventMass (conditional p w) E} := by
  apply conditional_tail _ _ (measurable_event p hp E) (integrable_event μ p hp E)
    (fun _ => mass_le _ _) hε
  rwa [event_eq μ p hp]

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Mixture
