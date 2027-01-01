/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.CurrentDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transport of the odd potential to the reflected real coordinate
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Escape
open scoped ComplexConjugate
variable {a s : ℝ}


local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0

/-- Use the positive half of the coordinate line to describe
the negative physical axis. -/
def reflected : Configuration 1 ≃ₗᵢ[ℝ] ℝ := axis.trans (LinearIsometryEquiv.neg ℝ)

/-- The reflected coordinate has the opposite sign. -/
theorem reflected_coord (x : Configuration 1) : reflected x = -x 0 := by
  change -axis x = _
  rw [axis_apply]

/-- Recover the physical coordinate from the reflected one. -/
theorem reflected_inverse (s : ℝ) : reflected.symm s 0 = -s := by
  have hh := reflected.apply_symm_apply s
  rw [reflected_coord] at hh
  exact neg_eq_iff_eq_neg.mp hh

/-- Restriction of a Schwartz wave to the reflected coordinate. -/
def test (g : Wave 1) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ reflected.symm.toContinuousLinearEquiv g.raw

/-- Evaluation of the reflected test. -/
theorem test_apply (g : Wave 1) (s : ℝ) : test g s = g (reflected.symm s) := rfl

/-- Coordinate translation after reflection has unit velocity
in the negative physical direction. -/
theorem reflected_step (s t : ℝ) :
    reflected.symm t = reflected.symm s + (s-t) • unit 0 := by
  apply reflected.injective
  rw [map_add,map_smul,reflected.apply_symm_apply,reflected.apply_symm_apply,
    reflected_coord,← coordinate_eval,coordinate_unit,ite_eq_left rfl,smul_eq_mul]
  ring

/-- First derivative of the pulled-back test. -/
theorem test_deriv (g : Wave 1) (s : ℝ) :
    HasDerivAt (test g) (-test (D₁ g) s) s := by
  have h₁ := line_derivative 0 g (reflected.symm s)
  have h₂ : HasDerivAt (fun t : ℝ => s-t) (-1) s := (hasDerivAt_id' s).const_sub s
  have h₃ := (show HasDerivAt (fun t : ℝ => g (reflected.symm s + t • unit 0))
      (test (D₁ g) s) (s-s) by rw [sub_self];exact h₁).scomp s h₂
  rw [neg_one_smul] at h₃
  refine h₃.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  rw [test_apply,reflected_step s t]
  rfl

/-- Reflection preserves the sign of the second derivative. -/
theorem test_twice (g : Wave 1) (s : ℝ) :
    deriv (deriv (test g)) s = test (D₁ (D₁ g)) s := by
  have he : deriv (test g) = fun x => -test (D₁ g) x :=
    funext fun x => (test_deriv g x).deriv
  rw [he,show deriv (fun x => -test (D₁ g) x) s = _ from (test_deriv (D₁ g) s).neg.deriv,neg_neg]

/-- Twice the physical Hamiltonian without the skew factor. -/
def energy (q : ℕ) : Operator (Wave 1) := P₁^2 + X₁^q

/-- The reflected differential expression agrees with the
physical operator when the monomial has odd degree. -/
theorem test_image (h : Odd q) (g : Wave 1) :
    image q (test g) = test (energy q g) := by
  funext s
  have hh : (P₁^2) g = -D₁ (D₁ g) := by
    rw [pow_two,Module.End.mul_apply,momentum,LinearMap.smul_apply,LinearMap.smul_apply,
      map_smul,← mul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul]
  rw [image,test_twice,test_apply,test_apply,test_apply,energy,LinearMap.add_apply,hh]
  change _ = -(D₁ (D₁ g) (reflected.symm s)) + (X₁^q) g (reflected.symm s)
  rw [Anharmonic.position_power,reflected_inverse,Complex.ofReal_neg,h.neg_pow,neg_mul,sub_eq_add_neg]

end Escape

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
