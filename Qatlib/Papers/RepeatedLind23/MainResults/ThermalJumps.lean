/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalSecond
public import Qatlib.Papers.Dissipative15.Truncation

@[expose] public section

/-!
# Evaluating the two thermal jump terms

The weights are `p` and `1-p`. A complex square root of `p-1` in the
second amplitude below Eq. (13) introduces only a phase.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Papers.Dissipative15.Truncation

variable {D : ℕ}

theorem zero_population (p : ℝ) : (lowerᴴ * state p * lower).trace = p := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply]
  simp [state, lower]

private theorem population (p : ℝ) :
    (lower * lowerᴴ * state p).trace = p ∧
    (lowerᴴ * lower * state p).trace = 1 - (p : ℂ) ∧
    (lower * lower * state p).trace = 0 ∧
    (lowerᴴ * lowerᴴ * state p).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply]
  simp [state, lower]

theorem noise_formula (V X : Operator D) (p : ℝ) :
    noise V p X = (p : ℂ) • lindbladTerm V X +
      (1 - (p : ℂ)) • lindbladTerm Vᴴ X := by
  have h₁ (A B : Operator 2) : (A * state p * B).trace = (B * A * state p).trace :=
    Matrix.trace_mul_cycle _ _ _
  have h₂ (A B : Operator 2) : (state p * A * B).trace = (A * B * state p).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  obtain ⟨ha,hb,hc,hd⟩ := population p
  unfold noise RIBudgets.commutator interaction
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, Matrix.traceRight_sub,
    Matrix.traceRight_add, discard, h₁, h₂, ha, hb, hc, hd, zero_smul]
  simp only [lindbladTerm, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]
  module

theorem jump_scale (V X : Operator D) (z : ℂ) :
    lindbladTerm (z • V) X = (star z * z) • lindbladTerm V X := by
  simp only [lindbladTerm, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
  module

/-- The standard pair of jumps with nonnegative weights. -/
def jump (V : Operator D) (p : ℝ) (b : Bool) : Operator D :=
  if b then (Real.sqrt (1-p) : ℂ) • Vᴴ else (Real.sqrt p : ℂ) • V

theorem jump_formula (V X : Operator D) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    noise V p X = lindbladTerm (jump V p false) X + lindbladTerm (jump V p true) X := by
  have hs {a : ℝ} (ha : 0 ≤ a) : star (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = a := by
    rw [← show (Real.sqrt a : ℂ) = star (Real.sqrt a : ℂ) by simp, ← sq,
      ← Complex.ofReal_pow, Real.sq_sqrt ha]
  rw [noise_formula]
  simp only [jump, Bool.false_eq_true, ite_false, ite_true, jump_scale, hs hp,
    hs (sub_nonneg.mpr hp'), Complex.ofReal_sub, Complex.ofReal_one]

/-- A literal complex amplitude squaring to `p−1` gives the same dissipator. -/
theorem imaginary_jump (V X : Operator D) {p : ℝ} (hp : p ≤ 1) :
    let z : ℂ := Complex.I * (Real.sqrt (1-p) : ℂ)
    z ^ 2 = p - (1 : ℂ) ∧ lindbladTerm (z • Vᴴ) X = lindbladTerm (jump V p true) X := by
  dsimp only
  constructor
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hp)]
    push_cast
    ring
  · simp only [jump, ite_true, jump_scale]
    congr 1
    rw [star_mul, mul_assoc, ← mul_assoc (star Complex.I) Complex.I,
      show star Complex.I = -Complex.I by simp, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
