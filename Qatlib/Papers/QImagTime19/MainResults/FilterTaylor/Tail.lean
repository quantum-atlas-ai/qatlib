/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowWork.Acquire
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relative dyadic accuracy for the small matrix exponentials
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterTaylor

open Matrix Finset
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource.AssembleFit (product product_work product_value)
open Qatlib.Papers.QImagTime19.MainResults.FilterScale (filterOp)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {X H : Matrix I I ℂ} {τ : ℝ} {b : ℕ}

/-- Keep terms through degree b+1. The omitted series has a factor of
the original step size, essential for repeated sweeps. -/
def polynomial (X : Matrix I I ℂ) (b : ℕ) :=
  ∑ j ∈ range (b+2), ((j.factorial:ℝ)⁻¹) • X^j

private theorem one_term (h : ‖X‖ ≤ 1/2) (b j : ℕ) :
    ‖(((j+(b+2)).factorial:ℝ)⁻¹) • X^(j+(b+2))‖ ≤
      ‖X‖ * (1/2:ℝ)^(b+1) * (1/2:ℝ)^j := by
  have hp : 1 ≤ ((j+(b+2)).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hp)).trans ?_
  refine (norm_pow_le _ _).trans ?_
  rw [add_comm j,pow_add,pow_succ ‖X‖ (b+1),mul_comm _ ‖X‖]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h _) (norm_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity) (by positivity)

private theorem geometric {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} (hf : Summable (fun j => ‖f j‖)) {x : ℝ} (b : ℕ)
    (hh : ∀ j, ‖f (j+(b+2))‖ ≤ x * (1/2:ℝ)^(b+1) * (1/2:ℝ)^j) :
    ‖(∑' j, f j) - ∑ j ∈ range (b+2), f j‖ ≤ x / 2^b := by
  rw [←hf.of_norm.sum_add_tsum_nat_add (b+2),add_sub_cancel_left]
  have hg : Summable (fun j => ‖f (j+(b+2))‖) := (summable_nat_add_iff (b+2)).mpr hf
  have h₁ : 0 ≤ (1/2:ℝ) := by norm_num
  have h₂ : (1/2:ℝ) < 1 := by norm_num
  refine (norm_tsum_le_tsum_norm hg).trans ((Summable.tsum_le_tsum
    hh hg ((summable_geometric_of_lt_one h₁ h₂).mul_left _)).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one h₁ h₂,pow_succ,one_div,inv_pow]
  ring

theorem remainder (h : ‖X‖ ≤ 1/2) (b : ℕ) :
    ‖NormedSpace.exp X - polynomial X b‖ ≤ ‖X‖ / 2^b := by
  rw [NormedSpace.exp_eq_tsum ℝ,polynomial]
  exact geometric (f := fun j => ((j.factorial:ℝ)⁻¹) • X^j)
    (NormedSpace.norm_expSeries_summable' (𝕂:=ℝ) X) b (one_term h b)

theorem filter (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (b : ℕ) :
    ‖filterOp H τ - polynomial ((-τ) • H) b‖ ≤ |τ| / 2^b := by
  have h : ‖(-τ) • H‖ ≤ |τ| := by
    rw [norm_smul,norm_neg,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hH
  exact (remainder (h.trans ht) b).trans (div_le_div_of_nonneg_right h (by positivity))

end Qatlib.Papers.QImagTime19.MainResults.FilterTaylor
