/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.EnergyGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison of harmonic and even-potential forms on the common domain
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


/-- Pairing with twice the harmonic or even Hamiltonian in
the ambient Hilbert space gives the positive form on the
Schwartz domain. -/
theorem quadratic (d : ℕ) (f : Wave 1) :
    RCLike.re (inner ℂ (inclusion 1 f) (inclusion 1 (energyOp d f))) =
      ‖momentum 0 f‖^2 + ‖((Coupled.Schrodinger.position 0)^d) f‖^2 :=
  energy_pairing d f

/-- The estimate X² ≤ I+X^(2d) in quadratic forms follows
from interpolation at unit scale. -/
theorem position_bound (hd : 0 < d) (f : Wave 1) :
    ‖Coupled.Schrodinger.position 0 f‖^2 ≤
      ‖f‖^2 + ‖((Coupled.Schrodinger.position 0)^d) f‖^2 := by
  let X := Coupled.Schrodinger.position (0:Fin 1)
  let R := max ‖f‖ ‖(X^d) f‖
  have h : ‖X f‖ ≤ R := by
    have hh := interpolate ((Coupled.Schrodinger.canonical 1).position 0) f
      zero_lt_one (show ‖f‖ ≤ R from le_max_left _ _)
      (by rw [one_pow,mul_one];exact le_max_right _ _) (show 1 ≤ d from hd)
    simpa only [pow_one,one_pow,mul_one] using hh
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rcases le_total ‖f‖ ‖(X^d) f‖ with h'|h'
  · rw [show R = ‖(X^d) f‖ from max_eq_right h']
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [show R = ‖f‖ from max_eq_left h']
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- On smooth vectors, the unscaled harmonic form is at
most the input norm squared plus the even potential form. -/
theorem form_domain (hd : 0 < d) (f : Wave 1) :
    RCLike.re (inner ℂ (inclusion 1 f) (inclusion 1 (energyOp 1 f))) ≤
      ‖inclusion 1 f‖^2 +
        RCLike.re (inner ℂ (inclusion 1 f) (inclusion 1 (energyOp d f))) := by
  rw [quadratic,quadratic,pow_one,← norm_wave]
  linarith only [position_bound hd f]

/-- A two-vector version suited to passing independently to
the closures of the two different Hamiltonians. -/
theorem form_mixed (hd : 0 < d) (f g : Wave 1) :
    2*RCLike.re (inner ℂ (inclusion 1 f) (inclusion 1 (energyOp 1 g))) -
      RCLike.re (inner ℂ (inclusion 1 g) (inclusion 1 (energyOp 1 g))) ≤
      ‖inclusion 1 f‖^2 + RCLike.re (inner ℂ (inclusion 1 f) (inclusion 1 (energyOp d f))) := by
  have hh : 0 ≤ RCLike.re (inner ℂ (inclusion 1 (f-g)) (inclusion 1 (energyOp 1 (f-g)))) := by
    rw [quadratic]
    positivity
  rw [map_sub,map_sub,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    map_sub,map_sub,map_sub] at hh
  have he : RCLike.re (inner ℂ (inclusion 1 g) (inclusion 1 (energyOp 1 f))) =
      RCLike.re (inner ℂ (inclusion 1 f) (inclusion 1 (energyOp 1 g))) := by
    rw [inner_re_symm,energy_symmetric]
  linarith only [hh,he,form_domain hd f]

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
