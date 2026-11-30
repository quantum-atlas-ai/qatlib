/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.EmpiricalL1LowerBounds
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteMaximumLikelihood

@[expose] public section


/-!
# Empirical Sampling and Likelihood Regression

Examples consume the empirical deviation and maximum likelihood laws: sub-Gaussian accuracy tails, the mean bound for a point distribution, necessary sample sizes from confidence events, a scanning comparator that keeps the initial candidate on ties, and support and log-likelihood error bounds for the decoder.
-/
set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.DouSamplingImplementationRegression

open scoped BigOperators Classical
noncomputable section

private def fair : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool where
  prob _ := 1/2
  nonneg _ := by norm_num
  sum_one := by simp

private def point : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool where
  prob b := if b then 1 else 0
  nonneg b := by cases b <;> norm_num
  sum_one := by simp

example {X : Type} [Fintype X] [DecidableEq X] (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X)
    (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun w : Fin n → X =>
      Real.sqrt (((Fintype.card X : ℝ)-1)/(n : ℝ))+u ≤
        Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.deviation p.prob w) ≤ Real.exp (-u^2*n/2) :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Accuracy.accuracy_tail p n hn u hu

example (n : ℕ) (hn : 0 < n) :
    (Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Accuracy.law point n).expect (Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.deviation point.prob) ≤
      Real.sqrt (1/(n : ℝ)) := by
  have h := Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Accuracy.mean_bound point n hn
  convert h using 1
  norm_num

example : fair.probEvent (fun w : Fin 3 → Bool => ∃ i, w i = true) = 7/8 := by
  rw [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLikelihoodConcentration.repeated_success fair 3 (fun x => x = true)]
  have hs : Finset.univ.filter (fun x : Bool => x = true) = {true} := by
    ext x; simp
  rw [hs]
  norm_num [fair]

example : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.tv fair point = 1/2 := by
  norm_num [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.tv, fair, point]

example : (1 : ℝ)/8 ≤ fair.probEvent (fun w : Fin 3 → Bool =>
    1 ≤ Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.deviation fair.prob w) := by
  have h := Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1LowerBounds.subset_event_lower fair 3 (by norm_num) {true}
  norm_num [fair] at h ⊢
  exact h

example {X : Type} [Fintype X] [DecidableEq X] (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X)
    (S : Finset X) (n : ℕ) (hn : 0 < n) (delta : ℝ)
    (h0 : 0 < ∑ x ∈ S, p.prob x) (h1 : (∑ x ∈ S, p.prob x) < 1)
    (hd : 0 < delta)
    (hb : p.probEvent (fun w : Fin n → X =>
      2*(1-∑ x ∈ S, p.prob x) ≤ Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.deviation p.prob w) ≤ delta) :
    Real.log delta/Real.log (∑ x ∈ S, p.prob x) ≤ (n : ℝ) :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1LowerBounds.confidence_necessary p n hn S delta h0 h1 hd hb

-- The finite comparison loop indeed selects the highest score; equal scores keep the initial candidate.
example : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximumLikelihood.scan (fun b : Bool => if b then (2 : ℝ) else 1)
    false [false,true,false] = true := by norm_num [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximumLikelihood.scan]
example : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximumLikelihood.scan (fun _ : Bool => (1 : ℝ))
    false [true,false,true] = false := by norm_num [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximumLikelihood.scan]

example {X : Type} [Fintype X] [DecidableEq X] {m n : ℕ}
    (q : Fin (m+1) → Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X) (truth : Fin (m+1)) :
    (q truth).probEvent (fun w : Fin n → X => Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximumLikelihood.decode q w ≠ truth) ≤
      ∑ c with c ≠ truth, (∑ x with (q c).prob x ≠ 0, (q truth).prob x)^n :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximumLikelihood.support_error_bound q truth

example {X : Type} [Fintype X] [DecidableEq X] {m n : ℕ}
    (q : Fin (m+1) → Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist X) (truth : Fin (m+1)) (a b d : Fin (m+1) → ℝ)
    (hp : ∀ c x, 0 < (q c).prob x) (hn : 0 < n)
    (hab : ∀ c, c ≠ truth → a c < b c) (hd : ∀ c, c ≠ truth → 0 < d c)
    (hr : ∀ c, c ≠ truth → ∀ x,
      Real.log ((q c).prob x)-Real.log ((q truth).prob x) ∈ Set.Icc (a c) (b c))
    (hm : ∀ c, c ≠ truth → (q truth).expect
      (fun x => Real.log ((q c).prob x)-Real.log ((q truth).prob x)) = -d c) :
    (q truth).probEvent (fun w : Fin n → X => Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximumLikelihood.decode q w ≠ truth) ≤
      ∑ c with c ≠ truth, Real.exp (-2*(n : ℝ)*(d c)^2/(b c-a c)^2) :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximumLikelihood.log_error_bound q truth a b d hp hn hab hd hr hm

end
end QatlibTests.DouSamplingImplementationRegression
