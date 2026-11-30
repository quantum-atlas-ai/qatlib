/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteInformationDivergence
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteDistributionVariation

@[expose] public section


/-!
# Finite Information Divergence Regression

Examples consume the finite distribution divergence laws: relative entropy adds over independent records, the testing and estimation lower bounds hold at the square-root rate, event distance is bounded by total variation with a repeated-trial transfer, and opposite point masses give total variation one.
-/
set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.DouInformationImplementationRegression
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence
open scoped BigOperators Classical
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]

example (p q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X) (hp : ∀ x, 0 < p.prob x) (hq : ∀ x, 0 < q.prob x)
    (n : ℕ) : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.kl (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records p n) (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records q n) = (n : ℝ)*Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.kl p q := Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.kl_records p q hp hq n

example (p q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X) (hp : ∀ x, 0 < p.prob x) (hq : ∀ x, 0 < q.prob x)
    (n : ℕ) (test : (Fin n → X) → Bool) :
    1-Real.sqrt ((n : ℝ)*Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.kl p q) ≤ Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.errorSum (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records p n) (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records q n) test :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records_testing_lower p q hp hq n test

example (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X) (hp : ∀ x, 0 < p.prob x) (n : ℕ)
    (test : (Fin n → X) → Bool) :
    1 ≤ Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.errorSum (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records p n) (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records p n) test := by
  simpa using Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records_testing_lower p p hp hp n test

example (p q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X) (hp : ∀ x, 0 < p.prob x) (hq : ∀ x, 0 < q.prob x)
    (test : (Fin 0 → X) → Bool) :
    1 ≤ Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.errorSum (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records p 0) (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records q 0) test := by
  simpa using Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records_testing_lower p q hp hq 0 test

example (p q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X) (S : Finset X) :
    |(∑ x ∈ S, p.prob x)-(∑ x ∈ S, q.prob x)| ≤ Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.tv p q :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteDistributionVariation.event_distance p q S

example (p q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X) (S : Finset X) (s eps : ℝ) (n : ℕ)
    (hs : s ≤ ∑ x ∈ S, p.prob x) (he : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.tv p q ≤ eps) :
    1-(1-s+eps)^n ≤ q.probEvent (fun w : Fin n → X => ∃ i, w i ∈ S) :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteDistributionVariation.repeated_transfer p q S s eps hs he n

example (p q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X) (hp : ∀ x, 0 < p.prob x) (hq : ∀ x, 0 < q.prob x)
    (n : ℕ) (est : (Fin n → X) → ℝ) (t0 t1 eps : ℝ) (hsep : 2*eps < t1-t0) :
    1-Real.sqrt ((n : ℝ)*Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.kl p q) ≤
      p.probEvent (fun w => eps < |est w-t0|) + q.probEvent (fun w => eps < |est w-t1|) :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records_estimation_lower p q hp hq n est t0 t1 eps hsep

-- Zero-support distributions may still use the TV event bound, but the KL bound, which is proved only for positive mass, is not abused here.
private def leftPoint : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool where
  prob b := if b then 0 else 1
  nonneg b := by cases b <;> norm_num
  sum_one := by simp
private def rightPoint : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool where
  prob b := if b then 1 else 0
  nonneg b := by cases b <;> norm_num
  sum_one := by simp
example : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.tv leftPoint rightPoint = 1 := by norm_num [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.tv, leftPoint, rightPoint]
example : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.errorSum leftPoint rightPoint id = 0 := by
  norm_num [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.errorSum, leftPoint, rightPoint]

end
end QatlibTests.DouInformationImplementationRegression
