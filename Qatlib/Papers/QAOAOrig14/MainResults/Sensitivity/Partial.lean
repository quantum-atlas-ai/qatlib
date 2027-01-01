/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sensitivity.Readout
public import Qatlib.Papers.QAOAOrig14.MainResults.Sensitivity.Smooth
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Partial derivatives in the grid search on page 3

Give both constants in the paper's O(m² + mn) assertion, keeping
the number of variables and the number of clauses separate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

namespace Sensitivity

private theorem line_diff (a : Fin p → ℝ) (i : Fin p) :
    Differentiable ℝ (fun t : ℝ => Function.update a i t) := by
  apply differentiable_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact differentiable_id
  · simp only [Function.update_of_ne h]
    exact differentiable_const _

variable (C : Clauses V I) (β γ : Fin p → ℝ) (i : Fin p)

/-- A mixer angle has partial derivative bounded by twice the product
of the clause and qubit counts. -/
theorem mixer_partial :
    let f := fun r : ℝ => C.mean (Function.update β i r) γ
    Differentiable ℝ f ∧ ∀ t, |deriv f t| ≤ 2 * Fintype.card I * Fintype.card V := by
  refine ⟨mean_diff C (line_diff β i) (differentiable_const γ),?_⟩
  intro t
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (by positivity)
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  refine (mean_error C _ _ _ _).trans_eq ?_
  rw [Finset.sum_eq_single i]
  · simp only [Function.update_self,sub_self,abs_zero,mul_zero,add_zero,mul_assoc]
  · intro j _ h
    simp [Function.update_of_ne h]
  · simp

/-- A cost angle has partial derivative bounded by twice the square
of the clause count. -/
theorem cost_partial :
    let f := fun r : ℝ => C.mean β (Function.update γ i r)
    Differentiable ℝ f ∧ ∀ t, |deriv f t| ≤ 2 * (Fintype.card I : ℝ)^2 := by
  refine ⟨mean_diff C (differentiable_const β) (line_diff γ i),?_⟩
  intro t
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (by positivity)
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  refine (mean_error C _ _ _ _).trans_eq ?_
  rw [Finset.sum_eq_single i]
  · simp only [Function.update_self,sub_self,abs_zero,mul_zero,zero_add]
    ring
  · intro j _ h
    simp [Function.update_of_ne h]
  · simp

end Sensitivity

end Qatlib.Papers.QAOAOrig14.MainResults
