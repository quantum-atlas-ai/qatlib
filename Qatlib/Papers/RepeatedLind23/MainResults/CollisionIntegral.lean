/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionTrace
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.TrotterCommutatorCombinatorics
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.ConjugationCommutatorCoefficients

@[expose] public section

/-!
# A trace-norm Taylor remainder for one joint evolution

Use the conjugation Duhamel identity and the trace-norm dual witness.
The estimate is dimension free and applies to all test operators.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Collision

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- An attaining real-linear witness for the trace norm. -/
theorem trace_witness (X : Matrix ι ι ℂ) :
    ∃ L : Matrix ι ι ℂ →L[ℝ] ℝ, L X = X.traceNorm ∧ ∀ Y, L Y ≤ Y.traceNorm := by
  obtain ⟨U,h⟩ := (Matrix.traceNorm_eq_max_re_tr_U X).1
  let L : Matrix ι ι ℂ →ₗ[ℝ] ℝ := {
    toFun := fun A => (U.val * A).trace.re
    map_add' := by intros; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    map_smul' := by
      intro a A
      rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]
      exact Complex.reCLM.map_smul a _ }
  exact ⟨L.toContinuousLinearMap, h, fun Y =>
    (Matrix.traceNorm_eq_max_re_tr_U Y).2 ⟨U,rfl⟩⟩

/-- An integrated bound with no dimension factor from a change of norm. -/
theorem integral_le {f : ℝ → Matrix ι ι ℂ} {g : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u ∈ Icc (0 : ℝ) t, (f u).traceNorm ≤ g u) :
    (∫ u in (0 : ℝ)..t, f u).traceNorm ≤ ∫ u in (0 : ℝ)..t, g u := by
  obtain ⟨L,hL,hb⟩ := trace_witness (∫ u in (0 : ℝ)..t, f u)
  rw [← hL, ← L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]
  exact intervalIntegral.integral_mono_on ht
    ((L.continuous.comp hf).intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (fun u hu => (hb _).trans (h u hu))

theorem conjugate_le (A B : Matrix ι ι ℂ) (hA : Aᴴ = -A) (u : ℝ) :
    (pfConjExp A B u).traceNorm ≤ B.traceNorm :=
  Matrix.traceNorm_sandwich_le
    (l2_norm_unitary_le_one (general_trotter_exp_unitary A u hA))
    (l2_norm_unitary_le_one (general_trotter_exp_unitary A (-u) hA))

theorem power_le (A B : Matrix ι ι ℂ) (n : ℕ) :
    (pfAdPower A B n).traceNorm ≤ (2 * ‖A‖) ^ n * B.traceNorm := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pfAdPower_succ, pow_succ', mul_assoc]
    exact (bracket_le _ _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

private theorem weight (n : ℕ) :
    (∫ u in (0 : ℝ)..1, (1 - u) ^ n / (n.factorial : ℝ)) =
    1 / ((n + 1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u => u ^ n),
    sub_self, sub_zero, integral_pow]
  simp [Nat.factorial_succ, div_mul_eq_div_div]

/-- Sharp factorial dependence at unit time, with the step absorbed in `A`. -/
theorem taylor_le (A B : Matrix ι ι ℂ) (hA : Aᴴ = -A) (n : ℕ) :
    (pfConjExp A B 1 - pfTaylorBefore (pfConjExp A B) (n+1) 1).traceNorm ≤
      (2 * ‖A‖) ^ (n+1) / ((n+1).factorial : ℝ) * B.traceNorm := by
  rw [pfConjExp_taylor_integral_remainder]
  let Y := pfAdPower A B (n + 1)
  let w (u : ℝ) := (1-u) ^ n / (n.factorial : ℝ)
  have hw : Continuous w := by unfold w; fun_prop
  refine le_trans (integral_le zero_le_one (hw.smul (pfConjExp_contDiff A Y).continuous)
    (hw.mul (continuous_const (y := Y.traceNorm))) ?_) ?_
  · intro u hu
    have hp : 0 ≤ w u := div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) n) (by positivity)
    have hm : w u • pfConjExp A Y u = (w u : ℂ) • pfConjExp A Y u :=
      RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
    rw [hm, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (conjugate_le A Y hA u) hp
  · simp only [Pi.mul_apply]
    rw [intervalIntegral.integral_mul_const]
    unfold w Y
    rw [weight]
    refine (mul_le_mul_of_nonneg_left (power_le A B (n+1)) (by positivity)).trans ?_
    exact le_of_eq (by ring)

end Qatlib.Papers.RepeatedLind23.MainResults.Collision
