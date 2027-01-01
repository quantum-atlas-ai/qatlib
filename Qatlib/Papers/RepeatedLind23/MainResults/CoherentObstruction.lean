/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentStep
public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionTrace

@[expose] public section

/-!
# A finite-time obstruction to Eqs. (16) and (28)

The initial state is coherent in the energy basis and satisfies the
centering condition. The constants are independent of the number of
interactions. A separate argument is needed for energy-diagonal baths.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- Left side of Eq. (16) for one bath qubit at total time `1/16`. -/
def error (n : ℕ) : ℝ :=
  correspondenceError (m := 1) generator (fun _ => model (1 / 16 / n))
    (fun _ => bath) (1 / 16) n

/-- Left side of Eq. (28) for the same data. -/
def truncatedError (n : ℕ) : ℝ :=
  secondError (m := 1) generator (fun _ => model (1 / 16 / n))
    (fun _ => bath) (1 / 16) n

private theorem test_im (z : ℂ) :
    z.im ≤ (lindbladSemigroup generator (1 / 16) lowering - z • lowering).traceNorm := by
  rw [flow_lowering, ← sub_smul, Matrix.traceNorm_smul, lowering_norm, mul_one]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
  exact le_abs_self _

private theorem time_eq (n : ℕ) (hn : 0 < n) :
    n * ((1 / 16 : ℝ) / n) = 1 / 16 := by
  field_simp

private theorem scale_eq (n : ℕ) (hn : 0 < n) :
    n * ((1 / 16 : ℝ) / n) * Real.sqrt (1 / 16 / n) / 4 = 1 / (256 * Real.sqrt n) := by
  rw [time_eq n hn, Real.sqrt_div (by norm_num), show Real.sqrt (1 / 16) = 1 / 4 by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  ring

/-- Every positive iteration count has an error at least a constant over `√n`. -/
theorem error_lower (n : ℕ) (hn : 0 < n) :
    1 / (256 * Real.sqrt n) ≤ error n := by
  have hp : (0 : ℝ) < 1 / 16 / n := by positivity
  have h := Collision.test_le generator
    (H := fun _ : Fin 1 => model (1 / 16 / n)) (fun _ => model_hermitian _)
    (B := fun _ => bath) (fun _ => bath_density) (t := 1 / 16) (by norm_num)
    n lowering_norm.le
  rw [composite_lowering hp] at h
  rw [← scale_eq n hn]
  exact (factor_im_lower hp n hn (time_eq n hn).le).trans ((test_im _).trans h)

/-- The same failure occurs for the second-order step, with no exponential tail. -/
theorem truncated_lower (n : ℕ) (hn : 0 < n) :
    1 / (256 * Real.sqrt n) ≤ truncatedError n := by
  have hp : (0 : ℝ) < 1 / 16 / n := by positivity
  have h := Collision.second_test_le generator (model (1 / 16 / n))
    bath_density (t := 1 / 16) (by norm_num) n lowering_norm.le
  rw [truncated_lowering hp] at h
  rw [← scale_eq n hn]
  exact (secondFactor_im_lower hp n hn (time_eq n hn).le).trans ((test_im _).trans h)

/-- In particular even the one-bath instance requires `Ω(ε⁻²)` RI maps. -/
theorem steps_required (n : ℕ) (hn : 0 < n) {ε : ℝ} (he : error n ≤ ε) :
    1 ≤ 65536 * ε ^ 2 * n := by
  have h := (div_le_iff₀ (by positivity)).mp ((error_lower n hn).trans he)
  have hs := pow_le_pow_left₀ (by norm_num) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  linarith

/-- No fixed multiplier in front of `1/n` works for all sufficiently large `n`. -/
theorem exceeds (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ C / n < error n ∧ C / n < truncatedError n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((256 * C) ^ 2) (N : ℝ))
  have hn' : N < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hn)
  have hp : 0 < n := Nat.zero_lt_of_lt hn'
  have hs : 256 * C < Real.sqrt n := by
    have hm : (256 * C) ^ 2 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
    exact lt_of_le_of_lt (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hm)
  have hu : C / n < 1 / (256 * Real.sqrt n) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hs (show 0 < Real.sqrt n by positivity),
      Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact ⟨n, hn', hu.trans_le (error_lower n hp), hu.trans_le (truncated_lower n hp)⟩

end Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
