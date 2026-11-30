/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.RationalLikelihoodTransport
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Regression Checks for Rational Likelihood Transport

Concrete laws drive the rational likelihood-transport statements: a one-sample certificate attains the exact event bound and exposes a spurious factor of two, zero observations give zero discrepancy, and the executed decoder's risk and fee receipts keep every original assumption.
-/
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.RationalLikelihoodTransport

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.RationalLikelihoodTransportRegression

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FiniteRationalLikelihood FiniteInformationDivergence
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open FiniteSelection
open scoped Classical

/-- An actual normalized law with a nonzero failure category. -/
def actual : FinDist Bool where
  prob b := if b then 3 / 4 else 1 / 4
  nonneg b := by cases b <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

/-- The reference has a structural zero, so positive-support assumptions would
exclude this genuine approximation use case. -/
def reference : FinDist Bool where
  prob b := if b then 1 else 0
  nonneg b := by cases b <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

/-- The one-sample input certificate is exactly one quarter TV. -/
theorem one_sample_tv : tv actual reference = 1 / 4 := by
  norm_num [tv, actual, reference, Fintype.sum_bool]

/-- One observation attains the TV event bound, detecting a spurious factor two
or a failure to include zero-mass reference categories. -/
theorem sharp_single_event :
    |actual.probEvent (fun w : Fin 1 → Bool => ∀ i, w i = true) -
      reference.probEvent (fun w : Fin 1 → Bool => ∀ i, w i = true)| = 1 / 4 := by
  rw [FiniteLikelihood.all_samples_mass actual 1 (fun b => b = true),
    FiniteLikelihood.all_samples_mass reference 1 (fun b => b = true)]
  norm_num [actual, reference, Finset.sum_filter, Fintype.sum_bool]

/-- The same two-observation event has actual difference seven sixteenths and
obeys the correctly normalized n*TV bound of one half. -/
theorem two_sample_event :
    |actual.probEvent (fun w : Fin 2 → Bool => ∀ i, w i = true) -
      reference.probEvent (fun w : Fin 2 → Bool => ∀ i, w i = true)| = 7 / 16 ∧
    |actual.probEvent (fun w : Fin 2 → Bool => ∀ i, w i = true) -
      reference.probEvent (fun w : Fin 2 → Bool => ∀ i, w i = true)| ≤ 1 / 2 := by
  constructor
  · rw [FiniteLikelihood.all_samples_mass actual 2 (fun b => b = true),
      FiniteLikelihood.all_samples_mass reference 2 (fun b => b = true)]
    norm_num [actual, reference, Finset.sum_filter, Fintype.sum_bool]
  · have h := SampleEventVariation.event_distance actual reference 2 (fun w => ∀ i, w i = true)
    norm_num only [one_sample_tv] at h
    exact h

section Literal
variable {X : Type} [Fintype X] {m n : ℕ}

/-- No observations gives exactly zero event discrepancy for arbitrary laws,
without a support, strict-positive or nonempty-alphabet premise. -/
theorem zero_observations (p q : FinDist X) (E : (Fin 0 → X) → Prop) :
    |p.probEvent E - q.probEvent E| = 0 := by
  have h := SampleEventVariation.event_distance p q 0 E
  simp only [Nat.cast_zero, zero_mul] at h
  exact le_antisymm h (abs_nonneg _)

/-- Literal actual-law risk/fee receipt for the same executed decoder. The TV
certificate is a raw input approximation budget, not the requested final risk. -/
theorem actual_support_and_gates_literal (p : FinDist X) (q : Fin (m + 1) → X → ℚ)
    (hq : ∀ c x, 0 ≤ q c x) (hsum : ∀ c, ∑ x, q c x = 1)
    (truth : Fin (m + 1)) (eps : ℝ)
    (happrox : tv p (distribution (q truth) (hq truth) (hsum truth)) ≤ eps)
    (B : ℕ) (hB : ∀ c x, width (q c x) ≤ B) :
    p.probEvent (fun w : Fin n → X => (decode q w).candidate ≠ truth) ≤
      (∑ c with c ≠ truth,
        (∑ x with (distribution (q c) (hq c) (hsum c)).prob x ≠ 0,
          (distribution (q truth) (hq truth) (hsum truth)).prob x) ^ n) + (n : ℝ) * eps ∧
    ∀ w : Fin n → X, (decode q w).gates ≤ (m + 1) *
      (2 * (n * binomialRatOpGateCap (1 + n * B)) +
        24 * (1 + n * B) ^ 2 + 20 * (1 + n * B)) :=
  RationalLikelihoodTransport.support_and_gates p q hq hsum truth eps happrox B hB

/-- Literal actual-law exponential risk consumer retains every original
log-likelihood hypothesis plus the separate one-sample approximation certificate. -/
theorem actual_log_risk_literal (p : FinDist X) (q : Fin (m + 1) → X → ℚ)
    (hq : ∀ c x, 0 ≤ q c x) (hsum : ∀ c, ∑ x, q c x = 1)
    (truth : Fin (m + 1)) (a b d : Fin (m + 1) → ℝ)
    (hpos : ∀ c x, 0 < (q c x : ℝ)) (hn : 0 < n)
    (hab : ∀ c, c ≠ truth → a c < b c) (hd : ∀ c, c ≠ truth → 0 < d c)
    (hrange : ∀ c, c ≠ truth → ∀ x,
      Real.log (q c x : ℝ) - Real.log (q truth x : ℝ) ∈ Set.Icc (a c) (b c))
    (hmean : ∀ c, c ≠ truth → (distribution (q truth) (hq truth) (hsum truth)).expect
      (fun x => Real.log (q c x : ℝ) - Real.log (q truth x : ℝ)) = -d c)
    (eps : ℝ) (happrox : tv p (distribution (q truth) (hq truth) (hsum truth)) ≤ eps) :
    p.probEvent (fun w : Fin n → X => (decode q w).candidate ≠ truth) ≤
      (∑ c with c ≠ truth, Real.exp (-2 * (n : ℝ) * (d c) ^ 2 / (b c - a c) ^ 2)) +
        (n : ℝ) * eps :=
  RationalLikelihoodTransport.log_risk p q hq hsum truth a b d hpos hn hab hd hrange hmean eps happrox

end Literal
end QatlibTests.RationalLikelihoodTransportRegression
