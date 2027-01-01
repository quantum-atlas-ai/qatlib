/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Symmetry on the physical Schwartz domain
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


/-- Symmetry of the even Hamiltonian and its powers on the
actual common domain, in the ambient Hilbert pairing. -/
theorem energy_symmetric (d : ℕ) (v w : Wave 1) :
    inner ℂ (inclusion 1 (energyOp d v)) (inclusion 1 w) =
      inner ℂ (inclusion 1 v) (inclusion 1 (energyOp d w)) := by
  change inner ℂ (energyOp d v) w = inner ℂ v (energyOp d w)
  have hc := canonical 1
  rw [energyOp,ham,LinearMap.add_apply,LinearMap.add_apply,
    Module.End.mul_apply,Module.End.mul_apply,inner_add_left,inner_add_right,
    Symplectic.symmetry (hc.momentum _),Symplectic.symmetry (hc.momentum _),
    symmetric_power (hc.position _)]

/-- Symmetry is preserved by adding the identity. -/
theorem shift_symmetric (d : ℕ) (v w : Wave 1) :
    inner ℂ (inclusion 1 (shiftedWave d v)) (inclusion 1 w) =
      inner ℂ (inclusion 1 v) (inclusion 1 (shiftedWave d w)) := by
  rw [shiftedWave,LinearMap.add_apply,LinearMap.add_apply,Module.End.one_apply,
    Module.End.one_apply,map_add,map_add,inner_add_left,inner_add_right,energy_symmetric]

/-- Symmetry extends algebraically to any fixed power. -/
theorem power_symmetric {B : Operator (Wave 1)}
    (h : ∀ v w : Wave 1, inner ℂ (inclusion 1 (B v)) (inclusion 1 w) =
      inner ℂ (inclusion 1 v) (inclusion 1 (B w))) (n : ℕ) (v w : Wave 1) :
    inner ℂ (inclusion 1 ((B^n) v)) (inclusion 1 w) =
      inner ℂ (inclusion 1 v) (inclusion 1 ((B^n) w)) := by
  induction n generalizing v w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,h,ih,← Module.End.mul_apply,← pow_succ,
      ← pow_succ']

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
