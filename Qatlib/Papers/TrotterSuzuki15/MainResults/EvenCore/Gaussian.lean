/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Ladder
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiating the one-dimensional vacuum Gaussian
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0


/-- Unnormalized Gaussian, in the coordinate where the
ground state solves g' = −xg. -/
def bell (x : ℝ) := Real.exp (-(x^2/2))

/-- Smoothness of the physical Gaussian. -/
theorem bell_smooth : ContDiff ℝ ∞ bell :=
  ((contDiff_id.pow 2).div_const 2).neg.exp

/-- The first order annihilation equation on the real line. -/
theorem bell_derivative (x : ℝ) : HasDerivAt bell (-(x*bell x)) x := by
  unfold bell
  convert ((((hasDerivAt_id' x).pow 2).div_const 2).neg.exp) using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

/-- Every polynomial weight has a finite Gaussian bound. -/
theorem bell_bound (k : ℕ) (x : ℝ) :
    ‖x‖^k * ‖bell x‖ ≤ (k.factorial : ℝ) * Real.exp 1 := by
  rw [Real.norm_eq_abs,bell,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hb : |x| ≤ x^2/2+1 := by nlinarith [sq_nonneg (|x|-1),sq_abs x]
  have h := Real.pow_div_factorial_le_exp (x := x^2/2+1) (by positivity) k
  rw [div_le_iff₀ (by positivity)] at h
  refine (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (abs_nonneg _) hb k).trans h) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- The Gaussian times a real polynomial, represented by the
operations needed for taking any number of derivatives. -/
inductive Envelope : (ℝ → ℝ) → Prop
  /-- Gaussian of degree zero. -/
  | initial : Envelope bell
  /-- Add two Gaussian multiples. -/
  | add {F G : ℝ → ℝ} : Envelope F → Envelope G → Envelope (fun x => F x + G x)
  /-- Change the sign of a Gaussian multiple. -/
  | neg {F : ℝ → ℝ} : Envelope F → Envelope (fun x => -F x)
  /-- Increase the polynomial degree by a factor of x. -/
  | linear {F : ℝ → ℝ} : Envelope F → Envelope (fun x => x*F x)

variable {F : ℝ → ℝ}

/-- Closure under differentiation follows from the product
rule and the annihilation equation. -/
theorem Envelope.differentiate (h : Envelope F) :
    Differentiable ℝ F ∧ Envelope (deriv F) := by
  induction h with
  | initial =>
    refine ⟨fun x => (bell_derivative x).differentiableAt,?_⟩
    rw [show deriv bell = fun x => -(x*bell x) from funext fun x => (bell_derivative x).deriv]
    exact .neg (.linear .initial)
  | @add F G _ _ ih jh =>
    refine ⟨ih.1.add jh.1,?_⟩
    rw [show deriv (fun x => F x + G x) = fun x => deriv F x + deriv G x from
      funext fun x => ((ih.1 x).hasDerivAt.add (jh.1 x).hasDerivAt).deriv]
    exact .add ih.2 jh.2
  | @neg F _ ih =>
    refine ⟨ih.1.neg,?_⟩
    rw [show deriv (fun x => -F x) = fun x => -deriv F x from
      funext fun x => (ih.1 x).hasDerivAt.neg.deriv]
    exact .neg ih.2
  | @linear F h ih =>
    refine ⟨differentiable_id.mul ih.1,?_⟩
    rw [show deriv (fun x => x*F x) = fun x => F x + x*deriv F x from
      funext fun x => by simpa only [one_mul] using!
        ((hasDerivAt_id' x).mul (ih.1 x).hasDerivAt).deriv]
    exact .add h (.linear ih.2)

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
