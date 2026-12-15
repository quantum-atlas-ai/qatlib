/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState

@[expose] public section


/-! Sparse-matrix predicates and finite weighted success statistics.

These functions specify algebraic events and weights. They do not construct an
estimator, constrain a sampling circuit, or justify free runtime and copy budgets.
-/
set_option autoImplicit false
noncomputable section
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace Qatlib.Papers.SDPBrandao16.MainResults.ProbabilityModel

/-- Probability of a predicate over the i.i.d. product law `q^⊗M` on the
sample vector `idx : Fin M → Fin m`. -/
noncomputable def iidProductProb {m M : ℕ} (q : Fin m → ℝ)
    (P : (Fin M → Fin m) → Prop) : ℝ :=
  by
    classical
    exact ∑ idx : Fin M → Fin m, if P idx then ∏ j, q (idx j) else 0

/-- The concentration event of source Eqs. (42)–(43): the empirical mean of
`e` and of `b` over the drawn indices both agree with their `q`-expectations
to within `κ + ν`. -/
def lemma11ConcentrationEvent {m M : ℕ} (b e q : Fin m → ℝ)
    (idx : Fin M → Fin m) (κ ν : ℝ) : Prop :=
  |(∑ i, q i * e i) - (∑ j, e (idx j)) / (M : ℝ)| ≤ κ + ν ∧
    |(∑ i, q i * b i) - (∑ j, b (idx j)) / (M : ℝ)| ≤ κ + ν


/-- **Row sparsity.**  A matrix `A : Operator n` is `s`-row-sparse when every row
`A i ·` has at most `s` nonzero entries (source Lemma 12's "`s`-sparse"). -/
def RowSparse {n : ℕ} (A : Operator n) (s : ℕ) : Prop := by
  classical
  exact ∀ i, (Finset.univ.filter (fun j => A i j ≠ 0)).card ≤ s

/-- Probability, under the finite law `w : Fin M → ℝ`, that the estimate
`est : Fin M → ℂ` is within `ε` of the target `target ∈ ℂ`. -/
def estimateSuccessProb {M : ℕ} (w : Fin M → ℝ) (est : Fin M → ℂ) (target : ℂ)
    (ε : ℝ) : ℝ := by
  classical
  exact ∑ i, if (‖est i - target‖ ≤ ε) then w i else 0


/-- Probability, under the finite law `w : Fin M → ℝ`, that every coordinate
estimate `est ω i` is within `hprec` of the target vector `target i`
(simultaneous correctness of the entry-oracle output). -/
def entryOracleSuccess {m M : ℕ} (w : Fin M → ℝ) (est : Fin M → Fin m → ℂ)
    (target : Fin m → ℂ) (hprec : ℝ) : ℝ := by
  classical
  exact ∑ ω, if (∀ i, ‖est ω i - target i‖ ≤ hprec) then w ω else 0


end Qatlib.Papers.SDPBrandao16.MainResults.ProbabilityModel
