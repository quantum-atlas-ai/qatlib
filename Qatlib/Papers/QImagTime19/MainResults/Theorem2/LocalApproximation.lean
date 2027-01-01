/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Tactic
public import Qatlib.Papers.QImagTime19.MainResults.LinearSpaceStep
public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.QLanczosVariational
public import Qatlib.Papers.QImagTime19.MainResults.SourceModel

@[expose] public section


/-!
# The printed local expression and the factor-dimension test

Equation (37) of [QImagTime19] is expanded algebraically below.
For the site-count target of Equation (38) see
`LatticeSupport.MarginalsWithin` and `LocalAccuracy.all_regions`.
-/

set_option autoImplicit false
noncomputable section


open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

open Qatlib.Papers.QImagTime19.MainResults

namespace Qatlib.Papers.QImagTime19.MainResults

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The qubit count of Theorem 2, Eq. (37), written in the literal paper form
`k(2C)^d ln^d(2√2 n (|S| + C ln^d(8nC(2C)^{d+1}ε^{-1})))` is the same real
number as `k ν^d` with `ν` the width `theorem2DomainWidth`. -/
theorem theorem2QubitCount_paper_form (k : ℕ) (C : ℝ) (d n S : ℕ) (ε : ℝ) :
    (k : ℝ) * (theorem2DomainWidth C d n S ε) ^ d =
      (k : ℝ) * (2 * C) ^ d *
        (Real.log (2 * Real.sqrt 2 * (n : ℝ) *
          ((S : ℝ) + C * (Real.log (8 * (n : ℝ) * C * (2 * C) ^ (d + 1) / ε)) ^ d))) ^ d := by
  rw [theorem2DomainWidth, mul_pow]
  ring

/-- Reindex a density matrix along a relabelling of the register. -/
def reindexMatrix {κ : Type*} (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  fun i j => ρ (e.symm i) (e.symm j)

/-- A test over arbitrary basis factorizations, with retained
dimension at most S. A physical region of S qubits has dimension
2^S. In particular, this predicate at S = 1 gives no information
about single-site error on normalized states, as witnessed by
`MarginalTarget.one_site_counterexample`. -/
def ReducedTraceDistanceLe (ψ φ : State ι) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : ι ≃ α × β), Fintype.card α ≤ S →
    traceDist (partialTraceRight (reindexMatrix e (pureDensity ψ)))
      (partialTraceRight (reindexMatrix e (pureDensity φ))) ≤ ε

end

end Qatlib.Papers.QImagTime19.MainResults
