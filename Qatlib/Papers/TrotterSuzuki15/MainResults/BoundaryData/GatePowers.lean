/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.ClosedGenerator
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite Laurent sums for a unitary Cayley transform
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


namespace Cayley
variable {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable {u v w : H₁} {G F : Gate H₁}


/-- Continuous linear operator underlying a physical unitary. -/
def linear (G : Gate H₁) : H₁ →L[ℂ] H₁ := G.toContinuousLinearEquiv.toContinuousLinearMap

/-- The operator action is the original action of the gate. -/
theorem linear_apply (G : Gate H₁) (u : H₁) : linear G u = G u := rfl

/-- The forward gate commutes with its inverse. -/
theorem forward_reverse (G : Gate H₁) : Commute (linear G) (linear G.symm) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [mul_apply_eq_comp,mul_apply_eq_comp,linear_apply,linear_apply,linear_apply,
    linear_apply,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply]

/-- A forward power preserves the entire state norm. -/
theorem power_norm (G : Gate H₁) (n : ℕ) (u : H₁) : ‖(linear G^n) u‖ = ‖u‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,linear_apply,LinearIsometryEquiv.norm_map,ih]

/-- Move a unitary to the left argument of the pairing. -/
theorem reverse_pair (G : Gate H₁) (u v : H₁) :
    inner ℂ u (G v) = inner ℂ (G.symm u) v := by
  conv_lhs => lhs; rw [← G.apply_symm_apply u]
  rw [LinearIsometryEquiv.inner_map_map]

/-- Forward and inverse powers are adjoints. -/
theorem power_pair (G : Gate H₁) (n : ℕ) (u v : H₁) :
    inner ℂ u ((linear G ^ n) v) = inner ℂ ((linear G.symm ^ n) u) v := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,linear_apply,reverse_pair,ih,
      pow_succ (linear G.symm),mul_apply_eq_comp,linear_apply]

/-- The difference between inverse and forward geometric
sums through exponent n. -/
def oddSum (G : Gate H₁) (n : ℕ) : H₁ →L[ℂ] H₁ :=
  ∑ j ∈ Finset.range n, (linear G.symm^(j+1) - linear G^(j+1))

/-- Exact evolution of a Cayley difference under one finite
Laurent sum. -/
theorem oddSum_apply (G : Gate H₁) (n : ℕ) (u : H₁) :
    oddSum G n (u - G u) = (linear G.symm^n) u + (linear G^n) (G u) - (u+G u) := by
  induction n with
  | zero => simp [oddSum]
  | succ n ih =>
    have hp (F : Gate H₁) (x : H₁) :
        (linear F^(n+1)) x = (linear F^n) (F x) := by
      rw [pow_succ,mul_apply_eq_comp,linear_apply]
    have hi : (linear G.symm^(n+1)) (G u) = (linear G.symm^n) u := by
      rw [hp,LinearIsometryEquiv.symm_apply_apply]
    have hr : oddSum G (n+1) = oddSum G n + (linear G.symm^(n+1) - linear G^(n+1)) :=
      Finset.sum_range_succ _ _
    have hs (A B : H₁ →L[ℂ] H₁) (x : H₁) : (A-B) x = A x - B x := rfl
    rw [hr,add_apply,hs (linear G.symm^(n+1)) (linear G^(n+1)),ih]
    rw [map_sub (linear G.symm^(n+1)),map_sub (linear G^(n+1)),hi,hp G u]
    abel

end Cayley

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
