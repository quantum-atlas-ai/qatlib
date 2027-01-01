/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.BoundaryFlux
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An outgoing oscillatory solution with algebraic amplitude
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


/-- Oscillatory phase on the negative half-line after
reflecting the configuration coordinate. -/
def phase (a s : ℝ) := s^(2*a+1)/(2*a+1)

/-- A model outgoing wave at large positive reflected
coordinate. Here a is one quarter of the potential degree. -/
def carrier (a s : ℝ) : ℂ :=
  (s^(-a):ℝ) * Complex.exp (Complex.I * (phase a s:ℂ))

/-- Logarithmic derivative of the outgoing wave. -/
def slope (a s : ℝ) : ℂ := -(a:ℂ)*(s:ℂ)⁻¹ + Complex.I * (s^(2*a):ℝ)

/-- The two terms of the logarithmic derivative differentiated. -/
def curvature (a s : ℝ) : ℂ :=
  (a:ℂ)*((s:ℂ)⁻¹)^2 + Complex.I * (2*a:ℂ) * (s^(2*a):ℝ) * (s:ℂ)⁻¹

/-- The scalar phase derivative is exactly the desired
position-dependent frequency. -/
theorem phase_deriv (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (phase a) (s^(2*a)) s := by
  have hh := (Real.hasDerivAt_rpow_const (x := s) (p := 2*a+1) (Or.inl hs.ne')).div_const
    (2*a+1)
  rw [add_sub_cancel_right,mul_div_cancel_left₀ _ (by positivity)] at hh
  exact hh

/-- Differentiating a real power and then regarding it as
complex, written with an inverse coordinate. -/
theorem power_deriv (a : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x : ℝ => ((x^a:ℝ):ℂ)) ((a:ℂ) * (s^a:ℝ) * (s:ℂ)⁻¹) s := by
  have h := (Real.hasDerivAt_rpow_const (x := s) (p := a) (Or.inl hs.ne')).ofReal_comp
  rw [Real.rpow_sub_one hs.ne',Complex.ofReal_mul,Complex.ofReal_div,div_eq_mul_inv,← mul_assoc] at h
  exact h

/-- First derivative of the outgoing wave away from zero. -/
theorem carrier_deriv (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (carrier a) (slope a s * carrier a s) s := by
  have hp := ((phase_deriv ha hs).ofReal_comp.const_mul Complex.I).cexp
  have hh := (power_deriv (-a) hs).mul hp
  convert hh using 1 <;> try rfl
  rw [slope,carrier,Complex.ofReal_neg]
  ring

/-- The logarithmic derivative is differentiable on the
positive half-line. -/
theorem slope_deriv (a : ℝ) (hs : 0 < s) : HasDerivAt (slope a) (curvature a s) s := by
  have hi := ((hasDerivAt_id' s).ofReal_comp.inv (Complex.ofReal_ne_zero.mpr hs.ne')).const_mul
    (-(a:ℂ))
  have hh := hi.add ((power_deriv (2*a) hs).const_mul Complex.I)
  convert hh using 1 <;> try rfl
  rw [curvature,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end Escape

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
