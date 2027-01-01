/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterWord.Input
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PolarDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An operator-norm perturbation bound uniform in the system size
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterWord

open Matrix Finset LocalSupport LocalFilter FilterScale
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Laws Weak Away)
open Qatlib.Papers.QImagTime19.MainResults.OrderedFilters (run ratio)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op Local mean overlap)

variable {N L : ℕ} {S : Finset (Fin N)} {s : Fin L → Finset (Fin N)}
  {H : Fin L → Op N} {A : Op N} {D : Finset (Option (Fin L))}
  {ψ : State (Bits N)} {τ : ℝ}

private theorem half : Real.exp (1/2) ≤ 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  norm_num at h
  exact h

private theorem bound (F X : Op N) (hf : ‖F‖ ≤ 2) (he : ‖F-1‖ ≤ 2*|τ|) :
    ‖FilterSupport.change F X‖ ≤ 6*|τ| *‖X‖ := by
  have h : FilterSupport.change F X = (F-1)ᴴ * X * F + X * (F-1) := by
    rw [FilterSupport.change,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.sub_mul,
      Matrix.one_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one]
    abel
  have he' : ‖(F-1)ᴴ‖ ≤ 2*|τ| := by rw [Matrix.l2_opNorm_conjTranspose]; exact he
  have h₁ := (norm_mul_le ((F-1)ᴴ * X) F).trans
    (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      he' (norm_nonneg X))) hf
      (norm_nonneg _) (by positivity))
  have h₂ := (norm_mul_le X (F-1)).trans (mul_le_mul_of_nonneg_left he (norm_nonneg X))
  rw [h]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- For one normalized generator term, the Heisenberg perturbation
costs at most six times the absolute time increment. -/
theorem norm_action (hH : ∀ i, ‖H i‖ ≤ 1) (hA : ‖A‖ ≤ 1) (ht : |τ| ≤ 1/2)
    (i : Option (Fin L)) (X : Op N) :
    ‖perturb H τ A i X‖ ≤ size τ i * ‖X‖ := by
  cases i with
  | none => exact (norm_mul_le A X).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg X))
  | some i =>
    refine bound (τ:=τ) _ X ((filter_norm (hH i) ht).trans half) ?_
    rw [norm_sub_rev]
    exact (LocalSolver.filter_distance (hH i) τ).trans
      (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr ht).trans half) (abs_nonneg τ))

end Qatlib.Papers.QImagTime19.MainResults.FilterWord
