/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Control-ancilla circuit for one short evolution

Equations (5)–(6) and Figure 1 of arXiv:1308.5424v3 give a circuit for one
factor of the Lie–Trotter word. The false and true slices of the joint
register record success and failure respectively. The postselection
calculation uses amplitudes, so it composes without renormalizing after
each successful factor.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.HamEvoPrec13.ControlCircuit

variable {I : Type*} [Fintype I]

/-- Attach the control ancilla in the zero state. -/
def attachZero (ψ : QState I) : QState (Bool × I) :=
  fun p => if p.1 then 0 else ψ p.2

/-- The action of the real symmetric Eq. (6) rotation R on the two control slices. -/
noncomputable def rotateControl (a b : ℂ) (ψ : QState (Bool × I)) :
    QState (Bool × I) :=
  fun p =>
    if p.1 then b * ψ (false, p.2) - a * ψ (true, p.2)
    else a * ψ (false, p.2) + b * ψ (true, p.2)

/-- P of Eq. (6) multiplies the true control slice by negative imaginary unit. -/
noncomputable def phaseControl (ψ : QState (Bool × I)) : QState (Bool × I) :=
  fun p => if p.1 then -Complex.I * ψ p else ψ p

/-- Select U on the true control slice and the identity on the false slice. -/
noncomputable def selectTarget (U : Matrix I I ℂ) (ψ : QState (Bool × I)) :
    QState (Bool × I) :=
  fun p => if p.1 then ApplyGate U (fun x => ψ (true, x)) p.2 else ψ p

/-- Run the four gates R, P, controlled U, and R on the zero-control input. -/
noncomputable def runControl (U : Matrix I I ℂ) (a b : ℂ) (ψ : QState I) :
    QState (Bool × I) :=
  rotateControl a b (selectTarget U (phaseControl (rotateControl a b (attachZero ψ))))

/-- The two measured control values give the exact success and failure amplitudes. -/
theorem runControl_branches (U : Matrix I I ℂ) (a b : ℂ) (ψ : QState I) (x : I) :
    runControl U a b ψ (false, x) = a ^ 2 * ψ x - Complex.I * b ^ 2 * ApplyGate U ψ x ∧
    runControl U a b ψ (true, x) = a * b * (ψ x + Complex.I * ApplyGate U ψ x) := by
  have hTrue : (fun x => phaseControl (rotateControl a b (attachZero ψ)) (true, x)) =
      (-Complex.I * b) • ψ := by
    funext x
    simp [phaseControl, rotateControl, attachZero, mul_assoc]
  have hFalse (x : I) :
      phaseControl (rotateControl a b (attachZero ψ)) (false, x) = a * ψ x := by
    simp [phaseControl, rotateControl, attachZero]
  constructor
  · change a * phaseControl (rotateControl a b (attachZero ψ)) (false, x) +
        b * ApplyGate U (fun y => phaseControl (rotateControl a b (attachZero ψ))
          (true, y)) x = _
    rw [hTrue, hFalse]
    simp only [ApplyGate, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · change b * phaseControl (rotateControl a b (attachZero ψ)) (false, x) -
        a * ApplyGate U (fun y => phaseControl (rotateControl a b (attachZero ψ))
          (true, y)) x = _
    rw [hTrue, hFalse]
    simp only [ApplyGate, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- Normalized Eq. (6) cosine coefficient in the short-angle regime. -/
noncomputable def cosCoeff (s : ℝ) : ℂ :=
  (↑(Real.sqrt (Real.cos s) / Real.sqrt (Real.cos s + Real.sin s)) : ℂ)

/-- Normalized Eq. (6) sine coefficient in the short-angle regime. -/
noncomputable def sinCoeff (s : ℝ) : ℂ :=
  (↑(Real.sqrt (Real.sin s) / Real.sqrt (Real.cos s + Real.sin s)) : ℂ)

/-- The zero-control branch is Eq. (5) divided by the normalization from Eq. (6). -/
theorem normalized_success (U : Matrix I I ℂ) (s : ℝ)
    (hc : 0 ≤ Real.cos s) (hs : 0 ≤ Real.sin s)
    (ψ : QState I) (x : I) :
    runControl U (cosCoeff s) (sinCoeff s) ψ (false, x) =
      ((Real.cos s : ℂ) * ψ x - Complex.I * (Real.sin s : ℂ) * ApplyGate U ψ x) /
        ((Real.cos s : ℂ) + (Real.sin s : ℂ)) := by
  have hc' : cosCoeff s ^ 2 = ((Real.cos s / (Real.cos s + Real.sin s) : ℝ) : ℂ) := by
    rw [cosCoeff, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt hc,
      Real.sq_sqrt (add_nonneg hc hs)]
  have hs' : sinCoeff s ^ 2 = ((Real.sin s / (Real.cos s + Real.sin s) : ℝ) : ℂ) := by
    rw [sinCoeff, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt hs,
      Real.sq_sqrt (add_nonneg hc hs)]
  rw [(runControl_branches U _ _ ψ x).1, hc', hs']
  push_cast
  rw [sub_div]
  simp only [div_eq_mul_inv]
  ring

end Qatlib.Papers.HamEvoPrec13.ControlCircuit
