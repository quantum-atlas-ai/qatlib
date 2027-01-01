/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.InputTail

@[expose] public section

/-!
# Transfer the centeredness and nondegeneracy assumptions

The product measure may have different marginals at all labels.
Its interval bound is fixed, and a positive second-moment floor
may be verified either in expectation or from the magnitudes.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid

open MeasureTheory Mixture
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {B a ε δ : ℝ} {N m : ℕ} (hB : 0 < B) (hN : 0 < N)

/-- Measurability of all grid probabilities. -/
theorem regular_law : regular (law hB hN) :=
  fun j => (continuous_grid hB hN j).measurable

/-- Single rounded coordinate under the original arbitrary law. -/
def rounded (μ : Measure (Input B)) [IsProbabilityMeasure μ] :=
  mixed μ (law hB hN) (regular_law hB hN)

variable (μ : Measure (Input B)) [IsProbabilityMeasure μ]

/-- Every bounded real sample has an integrable square. -/
theorem integrable_square : Integrable (fun w : Input B => w.val ^ 2) μ := by
  refine Integrable.of_bound (by fun_prop) (B^2) (ae_of_all _ ?_)
  intro w
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr w.property) _

/-- The zero-mean hypothesis survives averaging the random rounding. -/
theorem centered (hc : ∫ w, w.val ∂μ = 0) :
    (rounded hB hN μ).expect (weight B) = 0 := by
  rw [rounded,Mixture.expectation]
  simp only [unbiased, hc]

/-- The unconditional rounded moment dominates the original one. -/
theorem second :
    (∫ w, w.val ^ 2 ∂μ) ≤ (rounded hB hN μ).expect (fun j => weight B j ^ 2) := by
  rw [rounded,Mixture.expectation]
  refine integral_mono (integrable_square μ) (expectation_integrable μ _ (regular_law hB hN) _) (square hB hN)

/-- The lower amplitude assumption of Corollary 7 suffices, even
when some grid points have very small or zero coordinates. -/
theorem second_lower (ha : 0 < a) (h : ∀ᵐ w ∂μ, a ≤ |w.val|) :
    a^2 ≤ (rounded hB hN μ).expect (fun j => weight B j ^ 2) := by
  have he : (∫ _ : Input B, a^2 ∂μ) ≤ ∫ w, w.val ^ 2 ∂μ := by
    apply integral_mono_ae (integrable_const _) (integrable_square μ)
    filter_upwards [h] with w hw
    rw [← sq_abs w.val]
    exact pow_le_pow_left₀ ha.le hw _
  rw [integral_const,probReal_univ,one_smul] at he
  exact he.trans (second hB hN μ)

/-- Independent auxiliary rounding on all weights of this actual input. -/
def sample (w : Fin m → Input B) :=
  independentSampleLaw fun i => law hB hN (w i)

/-- The probability bound is an assertion about the original real
input, with conditional success measured over rounding only. -/
theorem typical (M : Fin m → Measure (Input B)) [∀ i, IsProbabilityMeasure (M i)]
    (E : (Fin m → Fin (N+1)) → Prop) [DecidablePred E] (hε : 0 < ε)
    (h : 1-δ ≤ eventMass (independentSampleLaw fun i => rounded hB hN (M i)) E) :
    1-δ/ε ≤ (Measure.pi M).real {w | 1-ε ≤ eventMass (sample hB hN w) E} :=
  input_tail M (fun _ => law hB hN)
    (fun _ j => (continuous_grid hB hN j).measurable) E hε h

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid
