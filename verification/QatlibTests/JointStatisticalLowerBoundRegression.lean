/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.PairedCategoricalRisk

@[expose] public section


/-!
# Joint Statistical Lower Bound Regression

Examples consume paired categorical risk bounds: the Pinsker route gives nonzero divergence between fair and biased coins, zero-sample tests keep the trivial lower bound, parameter-free decoding suffers Hamming risk one half per coordinate, and fully parameterized or randomized estimators meet their root-rate and seed-averaged lower bounds.
-/
set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.JointStatisticalLowerBoundRegression
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.PairedCategoricalLowerBound Qatlib.Concepts.MonteCarloMean.FinDistBounds.PairedCategoricalRisk
open scoped BigOperators Classical
noncomputable section

private def fair : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool where
  prob _ := 1/2
  nonneg _ := by norm_num
  sum_one := by norm_num

private def biased : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool where
  prob b := if b then 3/4 else 1/4
  nonneg b := by cases b <;> norm_num
  sum_one := by norm_num

/-- The exact `fair_positive` invariant under the original hypotheses and resource conventions. -/
private theorem fair_positive (b : Bool) : 0 < fair.prob b := by norm_num [fair]
/-- The exact `biased_positive` invariant under the original hypotheses and resource conventions. -/
private theorem biased_positive (b : Bool) : 0 < biased.prob b := by cases b <;> norm_num [biased]

-- A consumer with nonzero TV divergence: the sharp constant is actually used.
example : (1/8 : ℝ) ≤ Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.kl fair biased := by
  have h := Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinitePinsker.pinsker fair biased fair_positive biased_positive
  norm_num [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.tv, fair, biased] at h
  exact h

-- With zero samples there is still a genuine testing lower bound; zero-sample
-- division is not treated as a legitimate accuracy guarantee.
example (f : (Fin 0 → Bool) → Bool) :
    1 ≤ Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.errorSum (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records fair 0) (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records biased 0) f := by
  simpa using Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinitePinsker.records_testing fair biased fair_positive biased_positive 0 f

-- Without parameter information, decoding over arbitrarily many coordinates
-- has average Hamming risk at least `m/2`.
example (m n : ℕ) (dec : (Fin n → Bool) → Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad.Cube m) :
    (m : ℝ)/2 ≤ (∑ theta : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad.Cube m, ∑ i, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad.coordinateRisk (fun _ => fair) dec theta i) /
      (Fintype.card (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad.Cube m) : ℝ) := by
  simpa using Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad.average_hamming_lower (fun _ : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad.Cube m => fair)
    (fun _ => fair_positive) 0 (by intros; simp) dec

-- The constructed four-category distributions are genuinely normalized, and
-- the actual neighbor KL budget is checked.
example (theta : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad.Cube 2) :
    (∑ x, (Qatlib.Concepts.MonteCarloMean.FinDistBounds.PairedCategoricalLowerBound.pairedLaw 2 (by decide) (1/4) (by norm_num) (by norm_num) theta).prob x) = 1 :=
  (Qatlib.Concepts.MonteCarloMean.FinDistBounds.PairedCategoricalLowerBound.pairedLaw 2 (by decide) (1/4) (by norm_num) (by norm_num) theta).sum_one
example (theta : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad.Cube 2) (i : Fin 2) :
    Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.kl (Qatlib.Concepts.MonteCarloMean.FinDistBounds.PairedCategoricalLowerBound.pairedLaw 2 (by decide) (1/4) (by norm_num) (by norm_num) theta)
      (Qatlib.Concepts.MonteCarloMean.FinDistBounds.PairedCategoricalLowerBound.pairedLaw 2 (by decide) (1/4) (by norm_num) (by norm_num) (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad.flipAt i theta)) ≤ 1/8 := by
  have h := Qatlib.Concepts.MonteCarloMean.FinDistBounds.PairedCategoricalLowerBound.neighbor_kl_bound 2 (by decide) (1/4) (by norm_num) (by norm_num) theta i
  norm_num at h ⊢
  exact h

-- The fully parameterized endpoint: 20 categories, 100 records, and an
-- arbitrary real-vector-output estimator.
example (estimate : (Fin 100 → Fin 10 × Bool) → (Fin 10 × Bool → ℝ)) :
    ∃ p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin 10 × Bool), (∀ x, 0 < p.prob x) ∧
      Real.sqrt (10/(8*100 : ℝ))/4 ≤
        (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.records p 100).expect (fun w => ∑ x, |estimate w x-p.prob x|) := by
  exact Qatlib.Concepts.MonteCarloMean.FinDistBounds.PairedCategoricalRisk.exists_root_rate 10 100 (by decide) (by decide) estimate

-- Private random seeds are averaged over genuinely independent coin laws; the
-- hard input does not depend on the drawn seed.
example (estimate : Bool → (Fin 1 → Fin 1 × Bool) → (Fin 1 × Bool → ℝ)) :
    ∃ theta : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteAssouad.Cube 1, (1/16 : ℝ) ≤
      Qatlib.Concepts.MonteCarloMean.FinDistBounds.PairedCategoricalRisk.randomizedRisk fair (Qatlib.Concepts.MonteCarloMean.FinDistBounds.PairedCategoricalLowerBound.pairedLaw 1 (by decide) (1/4) (by norm_num) (by norm_num)) estimate theta := by
  have h := Qatlib.Concepts.MonteCarloMean.FinDistBounds.PairedCategoricalRisk.exists_randomized_budget fair 1 (by decide) (1/4) (by norm_num)
    (by norm_num) 1 estimate (by norm_num)
  norm_num at h ⊢
  exact h

end
end QatlibTests.JointStatisticalLowerBoundRegression
