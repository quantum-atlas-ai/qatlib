/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterTaylor.Tail
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Evaluate successive Taylor terms with one matrix product per new degree
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterTaylor

open Matrix Finset
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource.AssembleFit (product product_work product_value)
open Qatlib.Papers.QImagTime19.MainResults.FilterScale (filterOp)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {X H : Matrix I I ℂ} {τ : ℝ} {b : ℕ}

/-- One real reciprocal, a real scaling of each complex entry, and
a complex addition into the accumulating matrix. -/
def append (X P Y : Matrix I I ℂ) (j : ℕ) : Run (Matrix I I ℂ × Matrix I I ℂ) :=
  (product P X).bind fun B =>
    (⟨((j+1:ℕ):ℝ)⁻¹,1⟩ : Run ℝ).bind fun r =>
      (⟨r • B,2*(Fintype.card I)^2⟩ : Run (Matrix I I ℂ)).bind fun T =>
        ⟨(T,Y+T),2*(Fintype.card I)^2⟩

/-- Compute the last term and the whole partial sum through degree j. -/
def evaluate (X : Matrix I I ℂ) : ℕ → Run (Matrix I I ℂ × Matrix I I ℂ)
  | 0 => ⟨(1,1),0⟩
  | j+1 => (evaluate X j).bind fun z => append X z.1 z.2 j

omit [Nonempty I] in
theorem next (X : Matrix I I ℂ) (j : ℕ) :
    ((j+1:ℕ):ℝ)⁻¹ • ((((j.factorial:ℝ)⁻¹) • X^j)*X) =
      (((j+1).factorial:ℝ)⁻¹) • X^(j+1) := by
  rw [Matrix.smul_mul,smul_smul,Nat.factorial_succ,Nat.cast_mul,mul_inv,pow_succ]

omit [Nonempty I] in
theorem evaluate_value (X : Matrix I I ℂ) (j : ℕ) :
    (evaluate X j).value =
      (((j.factorial:ℝ)⁻¹) • X^j, ∑ i ∈ range (j+1), ((i.factorial:ℝ)⁻¹) • X^i) := by
  induction j with
  | zero => simp [evaluate]
  | succ j ih =>
    simp only [evaluate,Run.bind,append,ih,product_value,next]
    conv_rhs => rw [sum_range_succ]

omit [Nonempty I] in
theorem evaluate_work (X : Matrix I I ℂ) (j : ℕ) :
    (evaluate X j).work = j * (8*Fintype.card I^3 + 1 + 4*Fintype.card I^2) := by
  induction j with
  | zero => simp [evaluate]
  | succ j ih =>
    simp only [evaluate,Run.bind,append,ih,product_work]
    ring

end Qatlib.Papers.QImagTime19.MainResults.FilterTaylor
