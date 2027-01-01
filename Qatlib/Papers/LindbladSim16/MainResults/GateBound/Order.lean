/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Separation
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Growth of the printed gate estimate on the table family

The logarithms use base e. Changing to another fixed base does not alter
the polynomial-versus-exponential comparison.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W]

open Filter

/-- Eq. (8) on n+1 data wires with q=1, m=2ⁿ, τ=1 and the specified accuracy. -/
def printed (n : ℕ) :=
  (Real.log ((2:ℝ)^n / accuracy n) + (n+1:ℝ)) * Real.log (1/accuracy n) /
    Real.log (Real.log (1/accuracy n))

theorem log_accuracy (n : ℕ) :
    Real.log (1/accuracy n) = (7+n:ℝ)*Real.log 2 := by
  have he : 1/accuracy n = (2:ℝ)^(7+n) := by
    rw [accuracy,pow_add]
    norm_num
  rw [he,Real.log_pow]
  push_cast
  rfl

theorem log_labels (n : ℕ) :
    Real.log ((2:ℝ)^n / accuracy n) = (7+2*n:ℝ)*Real.log 2 := by
  rw [show (2:ℝ)^n / accuracy n = 2^n*(1/accuracy n) by ring,
    Real.log_mul (by positivity) (by have := accuracy_pos n; positivity),
    log_accuracy,Real.log_pow]
  ring

theorem log_lower (n : ℕ) : 1 ≤ Real.log (Real.log (1/accuracy n)) := by
  have h : Real.exp 1 ≤ Real.log (1/accuracy n) := by
    rw [log_accuracy]
    linarith only [Real.exp_one_lt_d9,Real.log_two_gt_d9,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.log_pos one_lt_two).le]
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h)

theorem printed_bound {n : ℕ} (hn : 0 < n) : printed n ≤ 88*(n:ℝ)^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have h₁ : Real.log ((2:ℝ)^n / accuracy n) + (n+1:ℝ) ≤ 11*n := by
    rw [log_labels]
    linarith only [hn',mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 7+2*n by positivity)]
  have h₂ : Real.log (1/accuracy n) ≤ 8*n := by
    rw [log_accuracy]
    linarith only [hn',mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 7+n by positivity)]
  have hp : 0 ≤ Real.log (1/accuracy n) := by
    rw [log_accuracy]
    exact mul_nonneg (by positivity) (Real.log_pos one_lt_two).le
  rw [printed,div_le_iff₀ (zero_lt_one.trans_le (log_lower n))]
  refine (mul_le_mul h₁ h₂ hp (by positivity)).trans ?_
  exact (show (11:ℝ)*n*(8*n) = 88*(n:ℝ)^2 by ring).le.trans
    (le_mul_of_one_le_right (by positivity) (log_lower n))

/-- Any fixed multiple of a polynomial is eventually below 2ⁿ. -/
theorem polynomial (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^k < (2:ℝ)^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1:ℝ) < 2 by norm_num)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hn
  exact hn

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
