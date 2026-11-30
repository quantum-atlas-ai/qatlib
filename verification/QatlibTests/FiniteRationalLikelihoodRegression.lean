/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteRationalLikelihood
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Finite Rational Likelihood Regression

Theorems run exact rational likelihood selection: both samples favor the matching candidate, ties keep the initial candidate, empty data has unit likelihood, structural zero probabilities stay exact, and close rationals are distinguished by strict comparison; the numeric products and support-exclusion probabilities are literal backend outputs.
-/
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteRationalLikelihood

set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.FiniteRationalLikelihoodRegression

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open FiniteSelection

/-- Two nontrivial rational Bernoulli candidates, supplied as numeric input data. -/
def table (c : Fin 2) (b : Bool) : ℚ :=
  if c = 0 then (if b then 1 / 4 else 3 / 4) else (if b then 3 / 4 else 1 / 4)

/-- Both samples favor candidate one, selected by actual Boolean arithmetic. -/
theorem selected_candidate :
    (FiniteRationalLikelihood.decode table (fun _ : Fin 2 => true)).candidate = 1 := by
  decide +kernel

/-- The opposite sample tuple selects the other candidate. -/
theorem reversed_samples :
    (FiniteRationalLikelihood.decode table (fun _ : Fin 2 => false)).candidate = 0 := by
  decide +kernel

/-- Equal nonzero likelihood products keep the initial candidate, without an
assumed tie-breaking certificate or a real comparison at runtime. -/
theorem exact_product_tie :
    (FiniteRationalLikelihood.decode table (fun i : Fin 2 => decide (i = 0))).candidate = 0 := by
  decide +kernel

/-- Empty data has empty-product likelihood one for every candidate. -/
theorem no_samples :
    (FiniteRationalLikelihood.decode table (Fin.elim0 : Fin 0 → Bool)).candidate = 0 := by
  decide +kernel

/-- Structural zero probabilities remain exact, rather than being clipped to
small positive floating probabilities before selection. -/
theorem zero_probability :
    (FiniteRationalLikelihood.decode
      (fun c : Fin 2 => fun b : Bool => if decide (c = 0) = b then (1 : ℚ) else 0)
      (fun _ : Fin 1 => false)).candidate = 1 := by
  decide +kernel

/-- Strict comparison distinguishes small close rationals and rejects equality. -/
theorem exact_comparison : (less (1 / 16) (1 / 15)).1 = true ∧
    (less (2 / 4) (1 / 2)).1 = false ∧ (less 0 0).1 = false := by
  decide +kernel

/-- Extremely close exact rational inputs are distinguished by the same actual
bit-list comparator; its nonzero work is retained. -/
theorem close_comparison_receipt :
    less (1 / (2 ^ 60)) (1 / (2 ^ 60 - 1)) = (true, 1051) := by
  decide +kernel

/-- Candidate selection and data-dependent gate totals belong to the same
numeric execution, including gcd work and repeated incumbent evaluation. -/
theorem concrete_receipts :
    ((FiniteRationalLikelihood.decode table (fun _ : Fin 2 => true)).candidate,
      (FiniteRationalLikelihood.decode table (fun _ : Fin 2 => true)).gates) = (1, 3634) ∧
    ((FiniteRationalLikelihood.decode table (fun _ : Fin 2 => false)).candidate,
      (FiniteRationalLikelihood.decode table (fun _ : Fin 2 => false)).gates) = (0, 6452) ∧
    (FiniteRationalLikelihood.decode table (fun i : Fin 2 => decide (i = 0))).gates = 4907 ∧
    (FiniteRationalLikelihood.decode table (Fin.elim0 : Fin 0 → Bool)).gates = 74 := by
  decide +kernel

/-- This numeric product is the actual output of the multiplication backend. -/
theorem product_zero_and_empty : (product [1 / 3, 0, 2 / 5]).1 = 0 ∧ product [] = (1, 0) := by
  decide +kernel

section Literal
variable {X : Type} [Fintype X] {m n : ℕ}
open scoped Classical

/-- Literal consumer of both original support-exclusion probabilities and the
same bit-decoder's all-sample gate bound from input widths alone. -/
theorem support_and_gate_literal (q : Fin (m + 1) → X → ℚ)
    (hq : ∀ c x, 0 ≤ q c x) (hsum : ∀ c, ∑ x, q c x = 1)
    (truth : Fin (m + 1)) (B : ℕ) (hB : ∀ c x, width (q c x) ≤ B) :
    (FiniteRationalLikelihood.distribution (q truth) (hq truth) (hsum truth)).probEvent
      (fun w : Fin n → X => (FiniteRationalLikelihood.decode q w).candidate ≠ truth) ≤
      (∑ c with c ≠ truth,
        (∑ x with (FiniteRationalLikelihood.distribution (q c) (hq c) (hsum c)).prob x ≠ 0,
          (FiniteRationalLikelihood.distribution (q truth) (hq truth) (hsum truth)).prob x) ^ n) ∧
    ∀ w : Fin n → X, (FiniteRationalLikelihood.decode q w).gates ≤ (m + 1) *
      (2 * (n * binomialRatOpGateCap (1 + n * B)) +
        24 * (1 + n * B) ^ 2 + 20 * (1 + n * B)) := by
  exact ⟨FiniteRationalLikelihood.support_error_bound q hq hsum truth,
    fun w => FiniteRationalLikelihood.decode_gates q w B hB⟩

/-- Literal exponential likelihood-risk consumer: the runtime decoder receives
only q and observations; positivity and log-gap hypotheses stay in the proof. -/
theorem logarithmic_risk_literal (q : Fin (m + 1) → X → ℚ)
    (hq : ∀ c x, 0 ≤ q c x) (hsum : ∀ c, ∑ x, q c x = 1)
    (truth : Fin (m + 1)) (a b d : Fin (m + 1) → ℝ)
    (hpos : ∀ c x, 0 < (q c x : ℝ)) (hn : 0 < n)
    (hab : ∀ c, c ≠ truth → a c < b c) (hd : ∀ c, c ≠ truth → 0 < d c)
    (hrange : ∀ c, c ≠ truth → ∀ x,
      Real.log (q c x : ℝ) - Real.log (q truth x : ℝ) ∈ Set.Icc (a c) (b c))
    (hmean : ∀ c, c ≠ truth →
      (FiniteRationalLikelihood.distribution (q truth) (hq truth) (hsum truth)).expect
        (fun x => Real.log (q c x : ℝ) - Real.log (q truth x : ℝ)) = -d c) :
    (FiniteRationalLikelihood.distribution (q truth) (hq truth) (hsum truth)).probEvent
      (fun w : Fin n → X => (FiniteRationalLikelihood.decode q w).candidate ≠ truth) ≤
      ∑ c with c ≠ truth, Real.exp (-2 * (n : ℝ) * (d c) ^ 2 / (b c - a c) ^ 2) :=
  FiniteRationalLikelihood.log_error_bound q hq hsum truth a b d hpos hn hab hd hrange hmean

end Literal
end QatlibTests.FiniteRationalLikelihoodRegression
