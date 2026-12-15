/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trace-norm bounds for the dissipative truncation

The Lindblad dissipator has an induced trace-norm bound with the squared jump
operator norms and absolute rates. The factorial error estimate of
[DiCandiaEtAl2015], Eq. (14) follows from the scalar Volterra inequality of
Eq. (12) and its zeroth-order starting bound. The recurrence is an explicit input,
so the estimate applies to any solution and sequence of approximants satisfying it,
including signed rates with a uniform absolute-rate bound.

[Scientific Reports article](https://doi.org/10.1038/srep09981)
-/

namespace Qatlib.Papers.Dissipative15.Truncation

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Qatlib.Concepts.MixedFidelity.FidelityMetric

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The Lindblad dissipator for one jump operator, before multiplying by its rate. -/
noncomputable def lindbladTerm (L X : Matrix I I ℂ) : Matrix I I ℂ :=
  L * X * Lᴴ - (1 / 2 : ℂ) • ((Lᴴ * L) * X + X * (Lᴴ * L))

omit [DecidableEq I] in
/-- Each dissipative term has trace zero. -/
theorem trace_lindblad_term (L X : Matrix I I ℂ) : (lindbladTerm L X).trace = 0 := by
  rw [lindbladTerm, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_mul_cycle L X Lᴴ, Matrix.trace_mul_comm X (Lᴴ * L), smul_eq_mul]
  ring

/-- The trace-norm contribution of one jump is bounded by twice its squared
operator norm times the trace norm of the argument. -/
theorem lindblad_term_trace_norm_le (L X : Matrix I I ℂ) :
    (lindbladTerm L X).traceNorm ≤ 2 * ‖L‖ ^ 2 * X.traceNorm := by
  have hx := Matrix.traceNorm_nonneg X
  let n := ‖L‖ ^ 2 * X.traceNorm
  have hj : (L * X * Lᴴ).traceNorm ≤ n := by
    calc
      _ ≤ (L * X).traceNorm * ‖Lᴴ‖ := Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
      _ ≤ (‖L‖ * X.traceNorm) * ‖Lᴴ‖ := mul_le_mul_of_nonneg_right
        (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _) (norm_nonneg _)
      _ = n := by rw [Matrix.l2_opNorm_conjTranspose]; dsimp [n]; ring
  have hK : ‖Lᴴ * L‖ ≤ ‖L‖ ^ 2 := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self]
  have hleft : ((Lᴴ * L) * X).traceNorm ≤ n :=
    (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans (mul_le_mul_of_nonneg_right hK hx)
  have hright : (X * (Lᴴ * L)).traceNorm ≤ n := by
    refine (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _).trans ?_
    simpa only [n, mul_comm] using mul_le_mul_of_nonneg_left hK hx
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_one]
    norm_num
  rw [lindbladTerm, sub_eq_add_neg]
  calc
    _ ≤ (L * X * Lᴴ).traceNorm +
        (-((1 / 2 : ℂ) • ((Lᴴ * L) * X + X * (Lᴴ * L)))).traceNorm :=
      Matrix.traceNorm_add_le _ _
    _ ≤ n + (1 / 2) * (n + n) := by
      rw [Matrix.traceNorm_neg, Matrix.traceNorm_smul, hhalf]
      exact add_le_add hj (mul_le_mul_of_nonneg_left
        ((Matrix.traceNorm_add_le _ _).trans (add_le_add hleft hright)) (by norm_num))
    _ = _ := by dsimp [n]; ring

/-- The dissipative generator for finitely many jump operators with real rates. -/
noncomputable def dissipativeGenerator {K : Type} [Fintype K] (γ : K → ℝ)
    (L : K → Matrix I I ℂ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ k, (γ k : ℂ) • lindbladTerm (L k) X

omit [DecidableEq I] in
/-- The generator's output has trace zero for any real rates. -/
theorem trace_dissipative_generator {K : Type} [Fintype K] (γ : K → ℝ)
    (L : K → Matrix I I ℂ) (X : Matrix I I ℂ) :
    (dissipativeGenerator γ L X).trace = 0 := by
  simp [dissipativeGenerator, Matrix.trace_sum, Matrix.trace_smul, trace_lindblad_term]

/-- Uniformly bounding the absolute rates yields a pointwise induced trace-norm
bound for the dissipative generator. -/
theorem dissipative_generator_trace_norm_le {K : Type} [Fintype K] (γ : K → ℝ)
    (L : K → Matrix I I ℂ) (X : Matrix I I ℂ) :
    (dissipativeGenerator γ L X).traceNorm ≤
      (∑ k, 2 * |γ k| * ‖L k‖ ^ 2) * X.traceNorm := by
  let Y : K → Matrix I I ℂ := fun k => (γ k : ℂ) • lindbladTerm (L k) X
  calc
    _ ≤ ∑ k, (Y k).traceNorm := by
      simpa only [dissipativeGenerator, Y, Complex.ofReal_one, one_smul, one_mul] using
        traceNorm_weighted_sum_le (fun _ : K => (1 : ℝ)) (fun _ => zero_le_one) Y
    _ ≤ ∑ k, |γ k| * (2 * ‖L k‖ ^ 2 * X.traceNorm) := by
      apply Finset.sum_le_sum
      intro k _
      rw [show Y k = (γ k : ℂ) • lindbladTerm (L k) X from rfl,
        Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (lindblad_term_trace_norm_le (L k) X) (abs_nonneg _)
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring

/-- The Volterra error recurrence gives the factorial bound for the truncated evolution.
The order-zero error starts at `M t / 2`, with `M` a uniform induced norm bound. -/
theorem volterra_factorial_remainder (M T : ℝ) (hM : 0 ≤ M) (err : ℕ → ℝ → ℝ)
    (hint : ∀ n t, t ∈ Set.Icc 0 T → IntervalIntegrable (err n) volume 0 t)
    (hbase : ∀ t ∈ Set.Icc 0 T, err 0 t ≤ M * t / 2)
    (hstep : ∀ n t, t ∈ Set.Icc 0 T →
      err (n + 1) t ≤ ∫ s in (0 : ℝ)..t, M * err n s)
    (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    err n t ≤ (M * t) ^ (n + 1) / (2 * ((n + 1).factorial : ℝ)) := by
  induction n generalizing t with
  | zero => simpa using hbase t ht
  | succ n ih =>
    let c := M ^ (n + 2) / (2 * ((n + 1).factorial : ℝ))
    have hpoly : IntervalIntegrable (fun s : ℝ => c * s ^ (n + 1)) volume 0 t :=
      (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, M * err n s := hstep n t ht
      _ ≤ ∫ s in (0 : ℝ)..t, c * s ^ (n + 1) := by
        apply intervalIntegral.integral_mono_on ht.1 ((hint n t ht).const_mul M) hpoly
        intro s hs
        have hb := mul_le_mul_of_nonneg_left (ih s ⟨hs.1, hs.2.trans ht.2⟩) hM
        refine hb.trans_eq ?_
        rw [mul_pow]
        dsimp [c]
        rw [pow_succ M (n + 1)]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        simp only [zero_pow (show n + 1 + 1 ≠ 0 by omega), sub_zero, mul_pow]
        dsimp [c]
        rw [Nat.factorial_succ (n + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp
        push_cast
        ring

end Qatlib.Papers.Dissipative15.Truncation
