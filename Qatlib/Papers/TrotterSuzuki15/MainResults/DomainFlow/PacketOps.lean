/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Packets
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiation and multiplication on the smooth packet domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge
open MeasureTheory
open scoped ContDiff



/-- Application of the zero packet. -/
@[simp] theorem zero_eval (x : ℝ) : (0 : Packet) x = 0 := rfl

/-- Pointwise addition of packets. -/
@[simp] theorem add_eval (f g : Packet) (x : ℝ) : (f+g) x = f x + g x := rfl

/-- Pointwise subtraction of packets. -/
@[simp] theorem sub_eval (f g : Packet) (x : ℝ) : (f-g) x = f x - g x := rfl

/-- Pointwise negation of a packet. -/
@[simp] theorem neg_eval (f : Packet) (x : ℝ) : (-f) x = -f x := rfl

/-- Pointwise complex scalar multiplication. -/
@[simp] theorem complex_eval (c : ℂ) (f : Packet) (x : ℝ) : (c • f) x = c * f x := rfl

/-- Pointwise real scalar multiplication. -/
@[simp] theorem real_eval (c : ℝ) (f : Packet) (x : ℝ) :
    (c • f) x = (c:ℂ) * f x := by
  rw [← Complex.coe_smul]
  rfl

/-- Domination by a constant times a fixed packet gives the
corresponding norm bound with the same coefficient. -/
theorem Packet.dominated {f g : Packet} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖f x‖ ≤ c*‖g x‖) : ‖f‖ ≤ c*‖g‖ := by
  have he : ‖f‖ ≤ ‖c • g‖ := Packet.mono fun x => by
    rw [real_eval,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
    exact h x
  rwa [norm_smul,Real.norm_of_nonneg hc] at he

/-- Differentiation gives an algebraic complex-linear operator
on smooth compactly supported wave functions. -/
def diff : Operator Packet where
  toFun f := packet (deriv f) (f.smooth.deriv') f.compact.deriv
  map_add' f g := by
    ext x
    change deriv (fun x => f x + g x) x = deriv f x + deriv g x
    exact ((f.smooth.differentiable (by simp) x).hasDerivAt.add
      (g.smooth.differentiable (by simp) x).hasDerivAt).deriv
  map_smul' c f := by
    ext x
    change deriv (fun x => c * f x) x = c * deriv f x
    exact ((f.smooth.differentiable (by simp) x).hasDerivAt.const_mul c).deriv

/-- Differentiation of the packet agrees with the ordinary derivative. -/
theorem Packet.derivative (f : Packet) (x : ℝ) : HasDerivAt f (diff f x) x :=
  (f.smooth.differentiable (by simp) x).hasDerivAt

/-- Multiplication by any smooth complex function preserves the packet domain.
The multiplier itself need not have compact support. -/
def multiply (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z) : Operator Packet where
  toFun f := packet (fun x => z x * f x) (hz.mul f.smooth) f.compact.mul_left
  map_add' f g := by ext x; exact mul_add (z x) (f x) (g x)
  map_smul' c f := by ext x; exact mul_left_comm (z x) c (f x)

/-- Pointwise evaluation of a multiplier. -/
@[simp] theorem multiply_eval (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z) (f : Packet) (x : ℝ) :
    multiply z hz f x = z x * f x := rfl

/-- Product rule on the common domain. -/
theorem diff_product (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z) (f : Packet) (x : ℝ) :
    diff (multiply z hz f) x = deriv z x * f x + z x * diff f x :=
  ((hz.differentiable (by simp) x).hasDerivAt.mul (f.derivative x)).deriv

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
