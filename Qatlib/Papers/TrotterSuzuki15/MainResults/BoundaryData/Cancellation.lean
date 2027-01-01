/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact cancellation of the growing negative potential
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


/-- The coordinate-independent part of the two derivative
terms cancels to a real inverse-square correction. -/
theorem riccati (a s : ℝ) :
    curvature a s + slope a s * slope a s =
      ((a:ℂ)*(a+1)) * ((s:ℂ)⁻¹)^2 - ((s^(2*a):ℝ):ℂ)^2 := by
  calc
    _ = ((a:ℂ)*(a+1)) * ((s:ℂ)⁻¹)^2 +
          Complex.I^2 * ((s^(2*a):ℝ):ℂ)^2 := by rw [curvature,slope];ring
    _ = _ := by rw [Complex.I_sq];ring

/-- Differentiating the first derivative gives the exact
second derivative in the tail. -/
theorem twice_deriv (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (deriv (carrier a))
      ((((a:ℂ)*(a+1)) * ((s:ℂ)⁻¹)^2 - ((s^(2*a):ℝ):ℂ)^2)*carrier a s) s := by
  rw [← riccati,add_mul,mul_assoc (slope a s)]
  have h := (slope_deriv a hs).mul (carrier_deriv ha hs)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with y hy
  exact (carrier_deriv ha hy).deriv

/-- Squaring the frequency gives the prescribed power of the
reflected coordinate. -/
theorem frequency_sq (h : 4*a = (q:ℝ)) (hs : 0 < s) :
    ((s^(2*a):ℝ):ℂ)^2 = (s:ℂ)^q := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,sq,← Real.rpow_add hs,
    show 2*a+2*a = (q:ℝ) by linarith,Real.rpow_natCast]

/-- The differential expression for a negative monomial
potential on the reflected line. The physical factor one half
will be restored at the unitary generator. -/
def image (q : ℕ) (f : ℝ → ℂ) (x : ℝ) := -(deriv (deriv f) x) - (x:ℂ)^q*f x

/-- The leading power cancels from the formal Hamiltonian
image, leaving only the square-integrable correction. -/
theorem carrier_image (ha : 0 < a) (h : 4*a = (q:ℝ)) (hs : 0 < s) :
    image q (carrier a) s = -((a:ℂ)*(a+1)) * ((s:ℂ)⁻¹)^2 * carrier a s := by
  rw [image,(twice_deriv ha hs).deriv,frequency_sq h hs]
  ring

/-- Exact norm of the oscillatory carrier. -/
theorem amplitude (a : ℝ) (hs : 0 < s) : ‖carrier a s‖ = s^(-a) := by
  rw [carrier,norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

end Escape

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
