/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.CenteredBinomialFibers
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteLikelihood
public import Mathlib.Tactic

@[expose] public section


/-!
# Centered Binomial Fiber Counting Regression

Examples check that the centered binomial split fiber count equals the binomial coefficient on concrete finite sets, including the symmetric and empty boundary cases and the failure of overlapping halves, and consume the finite likelihood support and decoder error bounds on fair versus point distributions.
-/
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLikelihood
set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.DouFiniteCountingRegression
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.CenteredBinomialFibers
open scoped BigOperators Classical

example {X : Type} [DecidableEq X] {n : ℕ} (A B : Finset X)
    (hAB : Disjoint A B) (hA : A.card = n) (hB : B.card = n) (v : ℕ) :
    ((A ∪ B).powerset.filter (fun S => (S ∩ A).card = (S ∩ B).card + v)).card =
      Nat.choose (2 * n) (n + v) := Qatlib.Concepts.MonteCarloMean.FinDistBounds.CenteredBinomialFibers.cbd_split_fiber_card A B hAB hA hB v

example : (({2,7} ∪ {3,5} : Finset ℕ).powerset.filter
    (fun S => (S ∩ {2,7}).card = (S ∩ {3,5}).card + 1)).card = 4 := by decide +kernel
example : Fintype.card {S : Finset (Fin 4) //
    (S ∩ Qatlib.Concepts.MonteCarloMean.FinDistBounds.CenteredBinomialFibers.cbdFirstHalf 2).card = (S ∩ Qatlib.Concepts.MonteCarloMean.FinDistBounds.CenteredBinomialFibers.cbdSecondHalf 2).card} = 6 := by
  have h := Qatlib.Concepts.MonteCarloMean.FinDistBounds.CenteredBinomialFibers.cbd_split_fiber_fin 2 0
  norm_num at h
  exact h
example : Fintype.card {S : Finset (Fin 4) //
    (S ∩ Qatlib.Concepts.MonteCarloMean.FinDistBounds.CenteredBinomialFibers.cbdSecondHalf 2).card = (S ∩ Qatlib.Concepts.MonteCarloMean.FinDistBounds.CenteredBinomialFibers.cbdFirstHalf 2).card + 1} = 4 := by
  simpa using Qatlib.Concepts.MonteCarloMean.FinDistBounds.CenteredBinomialFibers.cbd_split_fiber_symm 2 1
example : Fintype.card {S : Finset (Fin 0) //
    (S ∩ Qatlib.Concepts.MonteCarloMean.FinDistBounds.CenteredBinomialFibers.cbdFirstHalf 0).card = (S ∩ Qatlib.Concepts.MonteCarloMean.FinDistBounds.CenteredBinomialFibers.cbdSecondHalf 0).card + 1} = 0 := by
  simpa using Qatlib.Concepts.MonteCarloMean.FinDistBounds.CenteredBinomialFibers.cbd_split_fiber_fin 0 1
-- Overlapping halves violate the hypotheses of the original theorem and do not carry the same count.
example : (({0} : Finset ℕ).powerset.filter
    (fun S => (S ∩ {0}).card = (S ∩ {0}).card + 1)).card = 0 := by decide +kernel

private noncomputable def fair : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool where
  prob := fun _ => 1/2
  nonneg := fun _ => by norm_num
  sum_one := by norm_num [Fintype.sum_bool]
private def point : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool where
  prob := fun b => if b then 1 else 0
  nonneg := fun b => by cases b <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

example : fair.probEvent (fun w : Fin 3 → Bool => fair.probOf w ≤ point.probOf w) ≤ 1/8 := by
  have h := Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLikelihood.support_bound fair point 3
  have he : (∑ x with point.prob x ≠ 0, fair.prob x) ^ 3 = (1/8 : ℝ) := by
    rw [Finset.sum_filter, Fintype.sum_bool]
    norm_num [fair, point]
  rw [he] at h
  exact h
example : fair.probEvent (fun w : Fin 0 → Bool => fair.probOf w ≤ point.probOf w) = 1 := by
  norm_num [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probOf, fair]
-- With identical candidates all words tie, and the win-or-tie event still has mass 1; the tie case must not be dropped.
example : fair.probEvent (fun w : Fin 2 → Bool => fair.probOf w ≤ fair.probOf w) = 1 := by
  simpa [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent] using fair.sum_probOf 2

example {X : Type} [Fintype X] [DecidableEq X] (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X) {k m : ℕ}
    (q : Fin m → Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X) (r : Fin m) (decode : (Fin k → X) → Fin m)
    (hd : ∀ w, decode w ≠ r → p.probOf w ≤ (q (decode w)).probOf w) :
    p.probEvent (fun w => decode w ≠ r) ≤
      ∑ c with c ≠ r, (∑ x with (q c).prob x ≠ 0, p.prob x) ^ k :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLikelihood.decoder_error_bound p q r decode hd

end QatlibTests.DouFiniteCountingRegression
