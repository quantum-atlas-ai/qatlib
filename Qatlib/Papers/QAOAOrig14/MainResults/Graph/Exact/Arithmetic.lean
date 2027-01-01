/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact integer arithmetic model for the output coefficients
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

variable {K : Type}

/-- A finite integer expression on the histogram counts. All literal
operands are chosen before the graph is supplied. -/
inductive Arithmetic (K : Type) where
  /-- An integer constant. -/
  | literal (z : ℤ)
  /-- A single entry of the nonnegative histogram. -/
  | input (k : K)
  /-- Add two integer results. -/
  | plus (e f : Arithmetic K)
  /-- Multiply two integer results. -/
  | times (e f : Arithmetic K)

namespace Arithmetic

/-- Evaluate the expression and count one integer addition or
multiplication at each internal node. -/
def run (w : K → ℕ) : Arithmetic K → ℤ × ℕ
  | literal z => (z,0)
  | input k => (w k,0)
  | plus e f =>
    let a := run w e
    let b := run w f
    (a.1+b.1,a.2+b.2+1)
  | times e f =>
    let a := run w e
    let b := run w f
    (a.1*b.1,a.2+b.2+1)

/-- The fixed number of charged integer operations. -/
def work : Arithmetic K → ℕ
  | literal _ | input _ => 0
  | plus e f | times e f => work e + work f + 1

/-- The arithmetic instruction count does not depend on the input. -/
theorem work_eq (e : Arithmetic K) (w : K → ℕ) : (run w e).2 = work e := by
  induction e <;> simp_all only [run,work]

/-- Compile any rational polynomial into an integer numerator
program with a fixed positive denominator. Every rational constant
is split into its own numerator and denominator at compile time. -/
theorem compilation (P : MvPolynomial K ℚ) :
    ∃ (e : Arithmetic K) (d : ℕ), 0 < d ∧ ∀ w : K → ℕ,
      ((run w e).1 : ℚ)/d = MvPolynomial.eval (fun k => (w k : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨literal a.num,a.den,a.den_pos,fun w => ?_⟩
    rw [MvPolynomial.eval_C]
    exact a.num_div_den
  | add P Q hp hq =>
    obtain ⟨e,d,hd,he⟩ := hp
    obtain ⟨f,c,hc,hf⟩ := hq
    refine ⟨plus (times e (literal c)) (times f (literal d)),d*c,
      Nat.mul_pos hd hc,fun w => ?_⟩
    rw [map_add,← he,← hf]
    simp only [run,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    have hd₀ : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hc₀ : (c:ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp [hd₀,hc₀]
  | mul_X P k h =>
    obtain ⟨e,d,hd,he⟩ := h
    refine ⟨times e (input k),d,hd,fun w => ?_⟩
    rw [map_mul,MvPolynomial.eval_X,← he]
    simp only [run,Int.cast_mul,Int.cast_natCast]
    ring

end Arithmetic

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
