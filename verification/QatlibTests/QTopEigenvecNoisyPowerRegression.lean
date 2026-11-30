/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QTopEigenvec24.MainResults.NoisyPowerConvergence
import Qatlib.Papers.QTopEigenvec24.MainResults.SignRounding
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete consumers for noisy power iteration and sign rounding

The power iteration starts with both components nonzero, a negative leading
eigenvalue, a nonzero complementary block, and nonzero transverse noise.
The rounding example deliberately has one sign mismatch.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.QTopEigenvecNoisyPowerRegression

open Qatlib.Papers.QTopEigenvec24.MainResults.NoisyPowerConvergence
open Qatlib.Papers.QTopEigenvec24.MainResults.SignRounding

/-- The complementary eigenvalue of the two-dimensional example is one half. -/
private noncomputable def tail : ℂ →L[ℂ] ℂ :=
  ((↑(1 / 2 : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ ℂ

/-- A unit starting vector with nonzero leading and complementary components. -/
private noncomputable def initial : SplitVector ℂ :=
  WithLp.toLp 2 (↑(3 / 5 : ℝ), ↑(4 / 5 : ℝ))

/-- Noise has zero leading component and nonzero complementary component. -/
private noncomputable def error : SplitVector ℂ :=
  WithLp.toLp 2 (0, ↑(1 / 100 : ℝ))

/-- The example reaches absolute overlap at least seven eighths within a fixed
iteration budget satisfying the paper's logarithmic threshold. -/
private theorem noisy_example :
    ‖noisyPowerIterate (-1) tail initial (fun _ => error) 1600‖ = 1 ∧
      7 / 8 ≤ ‖(noisyPowerIterate (-1) tail initial (fun _ => error) 1600).fst‖ := by
  have h := noisy_power_iterate_overlap_of_dimension (-1) tail initial (fun _ => error) 1600 2
    (β := 1 / 2) (ε := 1 / 2)
  have hd : ‖(-1 : ℂ)‖ = 1 := by simp
  rw [hd] at h
  have hw : ‖initial‖ = 1 := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(↑(3 / 5 : ℝ) : ℂ)‖ ^ 2 + ‖(↑(4 / 5 : ℝ) : ℂ)‖ ^ 2) = 1
    norm_num [Complex.norm_real, Real.norm_eq_abs]
  have herror : ‖error‖ = 1 / 100 := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(0 : ℂ)‖ ^ 2 + ‖(↑(1 / 100 : ℝ) : ℂ)‖ ^ 2) = 1 / 100
    rw [norm_zero, Complex.norm_real, Real.norm_of_nonneg (by norm_num), zero_pow (by decide),
      zero_add, Real.sqrt_sq (by norm_num)]
  have hresult := h
    (by decide)
    (by norm_num [tail, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      ContinuousLinearMap.norm_id])
    (by norm_num) (by norm_num) (by norm_num) hw
    (by
      change 1 / (10 * Real.sqrt (2 : ℝ)) ≤ ‖(↑(3 / 5 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num), div_le_iff₀ (by positivity)]
      have hs : 1 ≤ Real.sqrt (2 : ℝ) := by
        simp
      linarith)
    (fun _ _ => by rw [herror]; norm_num)
    (fun _ _ => by
      change ‖(0 : ℂ)‖ ≤ (1 - 1 / 2) / (50 * Real.sqrt (2 : ℝ))
      rw [norm_zero]
      positivity)
    (by
      norm_num
      linarith [Real.log_le_sub_one_of_pos (show 0 < (80 : ℝ) by norm_num)])
  norm_num at hresult
  exact hresult

/-- A positive estimate in both coordinates misclassifies the negative target coordinate. -/
private theorem rounding_example :
    1 ≤ ‖(WithLp.toLp 2 (fun _ : Fin 2 => (3 / 4 : ℝ)) : EuclideanSpace ℝ (Fin 2)) -
      (WithLp.toLp 2 fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1)‖ ^ 2 := by
  let u : Fin 2 → Bool := fun i => decide (i = 0)
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => 3 / 4)
  have hdist : hammingDist u (fun i => roundSign (w i)) = 1 := by
    have hsign : ∀ i : Fin 2, roundSign (w i) = true := by
      intro i
      change decide ((0 : ℝ) ≤ 3 / 4) = true
      exact decide_eq_true (by norm_num)
    rw [show (fun i => roundSign (w i)) = fun _ => true from funext hsign]
    decide
  have h := hamming_rounding_le_sq_norm u w (a := 1) (by norm_num)
  rw [hdist] at h
  simpa [u, w] using h

#print axioms overlap_of_tangent_bound
#print axioms noisy_power_step_tangent
#print axioms noisy_power_iterate_tangent
#print axioms noisy_power_iterate_overlap
#print axioms noisy_power_iterate_overlap_of_dimension
#print axioms hamming_rounding_le_sq_norm
#print axioms noisy_example
#print axioms rounding_example

end QatlibTests.QTopEigenvecNoisyPowerRegression
