/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous control of unshifted powers by positivity
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger


open Anharmonic.EvenPower

/-- The unscaled physical even Hamiltonian is positive as a
form on Schwartz space. This proof keeps the multiplication
and kinetic contributions separate. -/
theorem energy_pairing (d : ℕ) (v : Wave 1) :
    RCLike.re (inner ℂ v (energyOp d v)) =
      ‖momentum 0 v‖^2 + ‖((Coupled.Schrodinger.position 0)^d) v‖^2 := by
  have hc := canonical 1
  rw [energyOp,ham,two_mul,pow_add,LinearMap.add_apply,Module.End.mul_apply,
    Module.End.mul_apply,inner_add_right,map_add,
    Symplectic.symmetry (hc.momentum _),symmetric_power (hc.position _),
    inner_self_eq_norm_sq,inner_self_eq_norm_sq]

/-- The shift simultaneously dominates the original vector
and its image under the unshifted operator. -/
theorem contraction (d : ℕ) (v : Wave 1) :
    ‖v‖ ≤ ‖shiftedWave d v‖ ∧ ‖energyOp d v‖ ≤ ‖shiftedWave d v‖ := by
  have h : 0 ≤ RCLike.re (inner ℂ v (energyOp d v)) := by
    rw [energy_pairing]
    positivity
  rw [shiftedWave,LinearMap.add_apply,Module.End.one_apply]
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq (𝕜 := ℂ)]
    linarith [sq_nonneg ‖energyOp d v‖]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq (𝕜 := ℂ)]
  linarith [sq_nonneg ‖v‖]

/-- The shift and every energy power commute on the common
domain. -/
theorem commute_powers (d n j : ℕ) : Commute (shiftedWave d ^ n) (energyOp d ^ j) := by
  have h : Commute (shiftedWave d) (energyOp d) := by
    rw [shiftedWave]
    exact (Commute.one_left _).add_left (Commute.refl _)
  exact (h.pow_left n).pow_right j

/-- A single shifted power bounds all the simultaneous
unshifted powers through that order on the test domain. -/
theorem dominates (d : ℕ) {j n : ℕ} (hj : j ≤ n) (v : Wave 1) :
    ‖(energyOp d ^ j) v‖ ≤ ‖(shiftedWave d ^ n) v‖ := by
  induction n generalizing j v with
  | zero =>
    have hj₀ : j = 0 := by omega
    simp [hj₀]
  | succ n ih =>
    rw [pow_succ' (shiftedWave d),Module.End.mul_apply]
    cases j with
    | zero => exact (ih (Nat.zero_le _) v).trans (contraction _ _).1
    | succ j =>
      rw [pow_succ (energyOp d),Module.End.mul_apply]
      refine (ih (by omega) (v := energyOp d v)).trans ?_
      have he := (commute_powers d n 1).eq
      rw [pow_one] at he
      rw [← Module.End.mul_apply,he,Module.End.mul_apply]
      exact (contraction _ _).2

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
