/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.EmpiricalL1Concentration

@[expose] public section


/-!
# Empirical L1 Concentration Intake Regression

Examples consume the raw empirical deviation tail bounds with the exact expectation: one-sided tails at exponent n u squared over two, two-sided tails doubled, the coordinate difference bounded by two over n, and concrete histogram deviations including the empty sample.
-/

set_option autoImplicit false
namespace QatlibTests.EmpiricalL1IntakeRegression
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration
open scoped BigOperators

/-- The raw tail bound with the exact expectation included: constant 2 on the two-sided tail and exponent n u²/2. -/
example {X : Type} [Fintype X] [DecidableEq X] (n : ℕ) (hn : 0<n)
    (p : Fin n → Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X) (target : X → ℝ) (u : ℝ) (hu : 0<u) :
    let μ := (Qatlib.Concepts.MonteCarloMean.FinDistBounds.independentSampleLaw p).expect (Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.deviation target)
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin n → X => μ+u ≤ Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.deviation target ω),
      (Qatlib.Concepts.MonteCarloMean.FinDistBounds.independentSampleLaw p).prob ω) ≤ Real.exp (-u^2*(n : ℝ)/2) ∧
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin n → X => u ≤ |deviation target ω-μ|),
      (Qatlib.Concepts.MonteCarloMean.FinDistBounds.independentSampleLaw p).prob ω) ≤ 2*Real.exp (-u^2*(n : ℝ)/2) :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.tail n hn p target u hu

example {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} (hn : 0<n)
    (target : X → ℝ) (ω τ : Fin n → X) (i : Fin n)
    (h : ∀ j, j≠i → ω j=τ j) : |deviation target ω-Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.deviation target τ| ≤ 2/(n : ℝ) :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.coordinate_difference hn target ω τ i h

example : Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.deviation (fun _ : Bool => (1/2 : ℝ)) (fun _ : Fin 2 => false)=1 := by
  norm_num [Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.deviation,Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.histogram,Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg,Fin.sum_univ_two,Fintype.sum_bool]
example : Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.deviation (fun _ : Bool => (1/2 : ℝ)) (![false,true] : Fin 2 → Bool)=0 := by
  simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.deviation,Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.histogram,Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg,Fintype.sum_bool,Fin.sum_univ_two]
  norm_num
example {X : Type} [Fintype X] [DecidableEq X] (x : X) :
    Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.histogram (fun i : Fin 0 => nomatch i) x=0 := by
  simp [Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.histogram,Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg]

end QatlibTests.EmpiricalL1IntakeRegression
