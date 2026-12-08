/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BayesDeepNet18.MainResults.SourceOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Distinct density inputs in [ZhaoEtAl2019BayesDeepNet], Lemma 2. -/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.BayesDeepNet18.MainResults

open Qatlib.Foundations.PureStateMath Qatlib.Papers.BayesDeepNet18.MainResults
open scoped ComplexOrder

/-- The printed modified swap S₂ is not Hermitian already in dimension two. -/
theorem s2_not_hermitian : ¬ (S2 2).IsHermitian := by
  intro h
  have he := congrArg (fun M : Matrix ((Fin 2 × Fin 2) × Fin 2)
    ((Fin 2 × Fin 2) × Fin 2) ℂ => M ((0, 1), 1) ((0, 1), 0)) h
  norm_num [Matrix.conjTranspose_apply, S2] at he

/-- The source allows two distinct pure computational-basis densities.
Their diagonal outer product is not Hermitian. -/
theorem diag_outer_counterexample :
    ∃ ρ₁ ρ₂ : Operator 2, IsDensityOperator ρ₁ ∧ IsDensityOperator ρ₂ ∧
      ¬ (diagOuterProduct ρ₁ ρ₂).IsHermitian := by
  let ρ₁ : Operator 2 := Matrix.diagonal fun j : Fin 2 => if j = 0 then 1 else 0
  let ρ₂ : Operator 2 := Matrix.diagonal fun j : Fin 2 => if j = 1 then 1 else 0
  refine ⟨ρ₁, ρ₂, ⟨Matrix.PosSemidef.diagonal ?_, ?_⟩,
    ⟨Matrix.PosSemidef.diagonal ?_, ?_⟩, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · norm_num [ρ₁, Matrix.trace, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num
  · norm_num [ρ₂, Matrix.trace, Fin.sum_univ_two]
  · intro h
    have he := congrArg (fun M : Operator 2 => M 1 0) h
    norm_num [diagOuterProduct, ρ₁, ρ₂, Matrix.conjTranspose_apply] at he

end Qatlib.Papers.BayesDeepNet18.MainResults
