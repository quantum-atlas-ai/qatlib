/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Mixture

@[expose] public section

/-!
# Independent rounding under an arbitrary product input law

Integrating the conditional product of finite kernels yields
the independent product of the integrated finite marginals. The
statement is valid even for singular or nonatomic input measures.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Mixture

open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {Ω X : Type} [MeasurableSpace Ω] [Fintype X] [DecidableEq X] {m : ℕ}
variable (μ : Fin m → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
variable (p : Fin m → Ω → FinDist X) (hp : ∀ i, regular (p i))

/-- Conditional finite law when all real inputs are fixed. -/
def conditional (w : Fin m → Ω) := independentSampleLaw fun i => p i (w i)

/-- Product of marginal mixtures for the independent rounded input. -/
def product :=
  independentSampleLaw fun i => mixed (μ i) (p i) (hp i)

include hp in
/-- The joint finite output is measurable as a function of the input. -/
theorem regular_conditional : regular (conditional p) := by
  intro x
  change Measurable (fun w : Fin m → Ω => ∏ i, (p i (w i)).prob (x i))
  exact Finset.measurable_prod (f := fun i (w : Fin m → Ω) => (p i (w i)).prob (x i))
    Finset.univ fun i _ => (hp i (x i)).comp (measurable_pi_apply i)

/-- Fubini transfers independence of the original real variables
to independence of the finite rounded parameters. -/
theorem product_eq :
    mixed (Measure.pi μ) (conditional p) (regular_conditional p hp) = product μ p hp := by
  unfold mixed product independentSampleLaw
  congr 1
  funext x
  exact integral_fintype_prod_eq_prod (μ := μ) (fun i a => (p i a).prob (x i))

variable (E : (Fin m → X) → Prop) [DecidablePred E]

/-- Integrate the event over the underlying real input before
using the finite-alphabet performance theorem. -/
theorem event_eq :
    (∫ w, eventMass (conditional p w) E ∂Measure.pi μ) = eventMass (product μ p hp) E := by
  rw [← product_eq]
  unfold eventMass
  rw [integral_finsetSum _ (f := fun j w => (conditional p w).prob j)
    (fun j _ => integrable _ _ (regular_conditional p hp) j)]
  rfl

include hp in
/-- Measurability of a conditional success probability. -/
theorem measurable_event : Measurable (fun w => eventMass (conditional p w) E) :=
  Finset.measurable_sum (f := fun j w => (conditional p w).prob j)
    _ fun j _ => regular_conditional p hp j

include hp in
/-- Integrability of the same success probability. -/
theorem integrable_event :
    Integrable (fun w => eventMass (conditional p w) E) (Measure.pi μ) :=
  integrable_finsetSum _ fun j _ => integrable _ _ (regular_conditional p hp) j

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Mixture
