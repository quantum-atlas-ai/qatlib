/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.PaddedPacking

@[expose] public section

/-!
# The exact printed estimate also fails with polynomially many rows

The growth comparison uses m ≤ N² for N data wires. This does not
preclude a different bound with an unspecified polynomial in N, as in
the broad complexity statement of Remark 3.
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

/-- The right side of Eq. (8) evaluated with the padded wire count,
normalized time one, width-one Pauli terms, and m=2^(2k). -/
def paddedPrinted (k : ℕ) :=
  (Real.log ((2:ℝ)^(2*k) / accuracy (2*k)) + width k) *
    Real.log (1/accuracy (2*k)) / Real.log (Real.log (1/accuracy (2*k)))

theorem padded_estimate {k : ℕ} (hk : 0 < k) :
    paddedPrinted k ≤ 144*(2:ℝ)^k*k := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hl : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have h₁ : Real.log ((2:ℝ)^(2*k) / accuracy (2*k)) + width k ≤ 16*(2:ℝ)^k := by
    rw [log_labels,width]
    push_cast
    linarith only [hp,he,mul_le_mul_of_nonneg_left hl
      (show (0:ℝ) ≤ 7+2*(2*k:ℝ) by positivity)]
  have h₂ : Real.log (1/accuracy (2*k)) ≤ 9*k := by
    rw [log_accuracy]
    push_cast
    linarith only [hp,mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 7+2*k by positivity)]
  have h₃ : 0 ≤ Real.log (1/accuracy (2*k)) := by
    rw [log_accuracy]
    exact mul_nonneg (by positivity) (Real.log_pos one_lt_two).le
  rw [paddedPrinted,div_le_iff₀ (zero_lt_one.trans_le (log_lower _))]
  refine (mul_le_mul h₁ h₂ h₃ (by positivity)).trans ?_
  exact (show 16*(2:ℝ)^k*(9*k) = 144*(2:ℝ)^k*k by ring).le.trans
    (le_mul_of_one_le_right (by positivity) (log_lower _))

/-- The conventional gate count claimed by Eq. (8) is impossible even
for q=1 and m bounded by the square of the actual data width. -/
theorem polynomial_obstruction {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, 2^(2*k) ≤ width k ^ 2 ∧
      ∃ f : Table (2*k), (input (paddedFamily f)).scale = 1 ∧
        ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program (Padded k) A g),
          (g : ℝ) ≤ C*paddedPrinted k →
          ¬ finiteDiamondNorm ((realize u).map - paddedTarget f) ≤
            ENNReal.ofReal (accuracy (2*k)) := by
  filter_upwards [eventually_ge_atTop 1,polynomial (680*144*C) 2] with k hk hg
  let r := ⌊C*(144*(2:ℝ)^k*k)⌋₊
  have hr : (r:ℝ) ≤ C*(144*(2:ℝ)^k*k) := Nat.floor_le (by positivity)
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm : (548+66*(2*k:ℝ)) * r < (2:ℝ)^(2*k) := by
    have ha : (548:ℝ)+66*(2*k) ≤ 680*k := by linarith
    refine (mul_le_mul ha hr (Nat.cast_nonneg r) (by positivity)).trans_lt ?_
    rw [two_mul k,pow_add]
    linarith only [mul_lt_mul_of_pos_right hg (show (0:ℝ) < 2^k by positivity)]
  have he : (548+66*(2*k))*r < 2^(2*k) := by exact_mod_cast hm
  obtain ⟨f,hf⟩ := padded_budget he
  refine ⟨polynomial_rows k,f,padded_scale f,?_⟩
  intro A _ _ g u h
  exact hf A g u (Nat.le_floor (h.trans (mul_le_mul_of_nonneg_left (padded_estimate hk) hc)))

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
