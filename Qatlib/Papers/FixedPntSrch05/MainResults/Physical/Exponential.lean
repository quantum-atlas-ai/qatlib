/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Database
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The corrected sign in Equation (7) and the matching lower bound

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

open ErrorScaling Real

/-- The true failure after a fixed maximum number of calls, as a function
of the initial success weight. This also defines the empty budget. -/
def miss (f : ℝ) (q : ℕ) := (1 - f) ^ (2*q+1)

/-- Operational interpretation, with the original data-test event. -/
theorem error [Fintype I] [DecidableEq I] (M : I → Bool)
    {ψ : QState I} (h : Normalized ψ) (q : ℕ) :
    result M false (coin (1/2)) ψ q = miss (mass M true ψ) q := by
  rw [miss,odd_error M h,← missed M h]

/-- Lower logarithmic bound complementary to 1-f ≤ exp(-f). -/
theorem log_lower (hf : f < 1) : -(f / (1-f)) ≤ log (1-f) := by
  have h : 0 < 1-f := by linarith
  have h₁ := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv,show (1-f)⁻¹ - 1 = f / (1-f) by field_simp; ring] at h₁
  linarith

/-- The two bounds have matching leading exponents for small f. -/
theorem exponential (hf : 0 ≤ f) (hu : f < 1) (q : ℕ) :
    exp (-((2*(q:ℝ)+1)*f)/(1-f)) ≤ miss f q ∧
    miss f q ≤ exp (-((2*(q:ℝ)+1)*f)) := by
  refine ⟨?_,error_le_exp_neg _ hf hu.le q⟩
  have hp := sub_pos.mpr hu
  change _ ≤ (1-f) ^ (2*q+1)
  conv_rhs => rw [← exp_log hp,← exp_nat_mul]
  refine exp_le_exp.mpr ?_
  push_cast
  rw [show -((2*(q:ℝ)+1)*f)/(1-f) = (2*(q:ℝ)+1)* -(f/(1-f)) by ring]
  exact mul_le_mul_of_nonneg_left (log_lower hu) (by positivity)

/-- A coarser bound with no denominator, sufficient to prove necessity. -/
theorem necessary (hf : 0 ≤ f) (hu : f ≤ 1/2) (q : ℕ) :
    exp (-(4*((q:ℝ)*f)+2*f)) ≤ miss f q := by
  refine le_trans (exp_le_exp.mpr ?_) (exponential hf (by linarith) q).1
  rw [le_div_iff₀ (by linarith : 0 < 1-f)]
  have h₁ : 0 ≤ (2*(q:ℝ)+1)*f := by positivity
  nlinarith only [mul_nonneg h₁ (sub_nonneg.mpr hu)]

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
