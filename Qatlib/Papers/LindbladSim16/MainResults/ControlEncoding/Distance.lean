/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Law

@[expose] public section

/-!
# Euclidean distance from domination of unnormalized weights
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}

private theorem scalar {x y : ℂ} {c : ℝ} (hc : 0 ≤ c) (h1 : c ≤ 1)
    (hx : (‖x‖:ℂ) = x) (hy : (‖y‖:ℂ) = y) (h : c*‖y‖^2 ≤ ‖x‖^2) :
    ‖x-y‖^2 ≤ ‖x‖^2+‖y‖^2-2*c*‖y‖^2 := by
  have le : c*‖y‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (show c^2 ≤ c by rw [sq]; exact mul_le_of_le_one_right hc h1)
      (sq_nonneg _)).trans h
  have he : x-y = ((‖x‖-‖y‖:ℝ):ℂ) := by rw [Complex.ofReal_sub,hx,hy]
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith only [mul_le_mul_of_nonneg_right le (norm_nonneg y)]

/-- If a nonnegative unit vector's squared coordinates dominate a
fraction c of a second one, their squared distance is at most 2(1-c). -/
theorem distance {I : Type} [Fintype I] (x y : I → ℂ) {c : ℝ} (hc : 0 ≤ c) (h1 : c ≤ 1)
    (hx : ∀ i, (‖x i‖:ℂ) = x i) (hy : ∀ i, (‖y i‖:ℂ) = y i)
    (hs : ∑ i, ‖x i‖^2 = 1) (ht : ∑ i, ‖y i‖^2 = 1)
    (h : ∀ i, c*‖y i‖^2 ≤ ‖x i‖^2) :
    (∑ i, ‖x i-y i‖^2) ≤ 2*(1-c) := by
  refine (Finset.sum_le_sum fun i _ => scalar hc h1 (hx i) (hy i) (h i)).trans_eq ?_
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hs,ht]
  ring

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
