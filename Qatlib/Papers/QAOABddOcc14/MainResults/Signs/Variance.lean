/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Separation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

@[expose] public section

/-!
# Variance of the circuit expectation over all sign assignments
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Signs

variable {n : ℕ}

open Readout Incidence
open Real (pi)
open scoped BigOperators

variable {T : Finset (Triple n)} {p q : Triple n}

variable {D : ℕ}

/-- Sum of a single row of the covariance matrix. -/
theorem row (hb : bounded T D) (hp : p ∈ T) (γ : ℝ) :
    (∑ q ∈ T, Cube.cov (α := T → Bool) (response p γ) (response q γ)) ≤
      ((6*D+3)*(D+1) : ℕ) := by
  calc
    _ ≤ ∑ q ∈ T, (if q ∈ window T p then (1:ℝ) else 0) := by
      refine Finset.sum_le_sum fun q hq => ?_
      by_cases h : q ∈ window T p
      · rw [ite_eq_left h]
        exact Cube.cov_le _ _ (response_le hp _) (response_le hq _)
      · rw [ite_eq_right h,cov_zero hp hq γ h]
    _ = ((T ∩ window T p).card : ℝ) := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (window_card hb hp)

/-- The measurement expectation as a half-weighted sum, on the common
sample space of all signed instances on T. -/
theorem split_score (γ : ℝ) (ε : T → Bool) :
    qaoaExp (ofAssign T ε) (-γ) (pi/4) = 1/2 * ∑ p ∈ T, response p γ ε := by
  rw [physical,present]
  rfl

/-- The ordered-pair formula with the quarter coming from the two
occurrences of the half-scaled objective in (55). -/
theorem variance_eq (T : Finset (Triple n)) (γ : ℝ) :
    varExp T (-γ) (pi/4) = 1/4 * ∑ p ∈ T, ∑ q ∈ T,
      Cube.cov (α := T → Bool) (response p γ) (response q γ) := by
  have h : varExp T (-γ) (pi/4) = 𝔼 ε : T → Bool,
      (qaoaExp (ofAssign T ε) (-γ) (pi/4) - meanExp T (-γ) (pi/4))^2 := by
    rw [varExp,← Finset.mul_sum,Fintype.expect_eq_sum_div_card]
    simp [assignWeight,div_eq_mul_inv,mul_comm]
  rw [h,mean_uniform,← Cube.expansion]
  simp_rw [split_score,← Finset.mul_expect,← mul_sub,mul_pow]
  rw [← Finset.mul_expect]
  norm_num

/-- The exact bound stated immediately after (57), for every m, D and
real phase, with no independence premise on nearby responses. -/
theorem variance (hb : bounded T D) (γ : ℝ) :
    varExp T (-γ) (pi/4) ≤ (T.card:ℝ)/4 * (6*D+3) * (D+1) := by
  rw [variance_eq]
  calc
    _ ≤ 1/4 * ∑ _p ∈ T, (((6*D+3)*(D+1) : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum (fun p hp => row hb hp γ)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul];push_cast;ring

end Qatlib.Papers.QAOABddOcc14.MainResults.Signs
