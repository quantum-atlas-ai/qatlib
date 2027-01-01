/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Readout.Mean
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform error bounds for finite products and phases

The error estimates used below are valid at finite degree and
remain independent of the number of qubits and of cancellations
between different signed coefficients.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Estimate

variable {I : Type}

/-- A finite product of factors in the closed unit disc remains
in that disc. -/
theorem product_unit (s : Finset I) (f : I → ℂ) (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => h i)

/-- Errors of unit-disc factors add even when zero factors occur. -/
theorem product_error (s : Finset I) (f g : I → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hg : ∀ i, ‖g i‖ ≤ 1) {B : ℝ} (h : ∀ i, ‖f i - g i‖ ≤ B) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ s.card * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    let F := ∏ j ∈ s, f j
    let G := ∏ j ∈ s, g j
    rw [show f i * F - g i * G = (f i - g i)*F + g i*(F-G) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (product_unit s f hf)).trans (h i)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans ih

/-- Uniform cubic remainder of sine on the unit interval. -/
theorem sine_error {x : ℝ} (hx : |x| ≤ 1) : |Real.sin x - x| ≤ |x|^3 := by
  rw [show Real.sin x - x = (Real.sin x - (x - x^3/6)) + -(x^3/6) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 6)]
  have hp := pow_le_pow_of_le_one (abs_nonneg x) hx (show 3 ≤ 5 by decide)
  linarith [Real.sin_bound hx,pow_nonneg (abs_nonneg x) 3]

/-- First-order approximation with a uniform quadratic error. -/
theorem exp_linear {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp (Complex.I*x) - (1 + Complex.I*x)‖ ≤ |x|^2 := by
  rw [← sub_sub]
  have hn : ‖Complex.I * (x : ℂ)‖ = |x| := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  simpa only [hn] using Complex.norm_exp_sub_one_sub_id_le (hn.trans_le hx)

/-- Keeping the cosine intact while removing the imaginary
linear term improves the error to cubic order. -/
theorem exp_cosine {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp (Complex.I*x) - ((Real.cos x : ℂ) + Complex.I*x)‖ ≤ |x|^3 := by
  rw [mul_comm Complex.I (x:ℂ),Complex.exp_ofReal_mul_I,
    show (Real.cos x:ℂ) + Real.sin x * Complex.I - ((Real.cos x:ℂ) + x*Complex.I) =
      (↑(Real.sin x - x) : ℂ) * Complex.I by push_cast;ring,
    norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact sine_error hx

end Qatlib.Papers.QAOACSP16.MainResults.Estimate
