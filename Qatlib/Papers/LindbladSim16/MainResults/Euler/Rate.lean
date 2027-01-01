/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Iteration
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Product
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Explicit rates for bounded total input size

The geometric factors are estimated even when the exact channel is
approximated by a non-trace-preserving map. The number of steps is free.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Euler

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m r : ℕ}

/-- A geometric remainder bounded without any smallness assumption. -/
theorem geometric_bound {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1+x)^n - 1 ≤ (n*x) * Real.exp (n*x) := by
  have hp := Real.add_one_le_exp x
  rw [add_comm] at hp
  have he := pow_le_pow_left₀ (by positivity) hp n
  rw [← Real.exp_nat_mul] at he
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(n*x))) (Real.exp_pos (n*x)).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at h
  linarith only [he,h]

/-- A concrete 1/n bound when the dimensionless total length is at most B. -/
theorem geometric_rate {x B : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 ≤ x)
    (h : n*x ≤ B) :
    (1+x^2)^n - 1 ≤ B^2 * Real.exp (B^2) / n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (n:ℝ)*(n*x^2) ≤ B^2 :=
    (show (n:ℝ)*(n*x^2) = (n*x)^2 by ring).le.trans
      (pow_le_pow_left₀ (by positivity) h _)
  have ha : (n:ℝ)*x^2 ≤ B^2 :=
    (le_mul_of_one_le_left (by positivity) hn').trans hs
  refine (geometric_bound (sq_nonneg x) n).trans ?_
  rw [le_div_iff₀ (by positivity)]
  rw [mul_comm _ (n:ℝ),← mul_assoc]
  exact mul_le_mul hs (Real.exp_le_exp.mpr ha) (Real.exp_pos _).le (sq_nonneg B)

namespace Spec

variable (S : Spec D m)

/-- A joint 1/n budget for the successful column and the linear map. -/
theorem segment_bounds {t B : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n)
    (h : n*(t*S.size) ≤ B) :
    ‖errorGram (S.kraus t) n‖ ≤ B^2 * Real.exp (B^2) / n ∧
    finiteDiamondNorm (S.step t ^ n - S.flow (n*t) (by positivity)) ≤
      ENNReal.ofReal (2 * (B^2 * Real.exp (B^2) / n)) := by
  have hb := geometric_rate hn (mul_nonneg ht S.size_nonneg) h
  exact ⟨(S.product_defect ht n).trans hb,(S.power_diamond ht n).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb zero_le_two))⟩

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
