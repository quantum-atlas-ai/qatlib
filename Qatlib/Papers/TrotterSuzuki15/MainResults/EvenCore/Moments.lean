/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Primitive
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Homogeneous moments and the shifted differential expression
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory


/-- Unweighted integral as a linear functional on test packets. -/
def mass : Packet →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x
  map_add' f g := by
    simp only [add_eval]
    exact integral_add (f.smooth.continuous.integrable_of_hasCompactSupport f.compact)
      (g.smooth.continuous.integrable_of_hasCompactSupport g.compact)
  map_smul' c f := by
    simp only [complex_eval,RingHom.id_apply,smul_eq_mul]
    exact integral_const_mul _ _

/-- Multiplication of packets by a real smooth function. -/
def times (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Operator Packet :=
  multiply (fun x => (f x:ℂ)) (Complex.ofRealCLM.contDiff.comp hf)

/-- Pointwise value of the real multiplier. -/
theorem times_eval (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (v : Packet) (x : ℝ) :
    times f hf v x = (f x:ℂ) * v x := rfl

/-- Product rule with the ordinary real derivative of the multiplier. -/
theorem times_diff (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (v : Packet) (x : ℝ) :
    diff (times f hf v) x = Complex.ofReal (deriv f x)*v x + (f x:ℂ)*diff v x := by
  exact (((hf.differentiable (by simp) x).hasDerivAt.ofReal_comp).mul (v.derivative x)).deriv

/-- First homogeneous moment on compact test functions. -/
def first (d : ℕ) := mass.comp (times (primary d) (primary_smooth d))

/-- Second homogeneous moment on compact test functions. -/
def second (d : ℕ) := mass.comp (times (secondary d) (secondary_smooth d))

/-- Smoothness of the shifted potential. -/
theorem potential_smooth (d : ℕ) : ContDiff ℝ ∞ (potential d) :=
  contDiff_const.add (contDiff_id.pow _)

/-- The shifted physical Hamiltonian restricted to compact
smooth functions on the coordinate line. -/
def shiftedOperator (d : ℕ) : Operator Packet :=
  times (potential d) (potential_smooth d) - diff*diff

/-- The differential expression for the shifted operator. -/
theorem shifted_eval (d : ℕ) (v : Packet) (x : ℝ) :
    shiftedOperator d v x = (potential d x:ℂ)*v x - diff (diff v) x := rfl

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
