/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Embedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The shifted test operator is the physical Hamiltonian restriction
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

/-- The positive shift of twice the physical Hamiltonian
on one-mode Schwartz space. -/
def shiftedWave (d : ℕ) : Operator (Wave 1) := 1 + energyOp d

/-- The coordinate-line derivative on Schwartz functions
coincides with differentiation of the original test. -/
theorem lift_derivative (v : Packet) : derivative 0 (lift v) = lift (diff v) := by
  apply Wave.ext
  intro x
  have he : (fun t : ℝ => lift v (x+t • unit 0)) = fun t => v (x 0+t) := by
    funext t
    rw [lift_apply,← coordinate_eval,map_add,map_smul,coordinate_unit,
      ite_eq_left rfl,smul_eq_mul,mul_one,coordinate_eval]
  have hd := line_derivative 0 (lift v) x
  rw [he] at hd
  rw [lift_apply]
  simpa only [add_zero] using hd.unique (shifted_derivative v (x 0) 0)

/-- Squaring the momentum produces minus the second spatial
derivative in the physical convention. -/
theorem lift_kinetic (v : Packet) :
    momentum 0 (momentum 0 (lift v)) = -lift (diff (diff v)) := by
  rw [momentum,LinearMap.smul_apply,LinearMap.smul_apply,lift_derivative,
    map_smul,lift_derivative,← mul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul]

/-- The scalar shifted differential expression is the
restriction of the shifted Hamiltonian on Schwartz space. -/
theorem shifted_lift (d : ℕ) (v : Packet) :
    shiftedWave d (lift v) = lift (shiftedOperator d v) := by
  rw [shiftedWave,LinearMap.add_apply,Module.End.one_apply,energyOp,ham,
    LinearMap.add_apply,Module.End.mul_apply,lift_kinetic]
  apply Wave.ext
  intro x
  change lift v x + (-(lift (diff (diff v)) x) + ((Coupled.Schrodinger.position 0)^(2*d)) (lift v) x) =
    lift (shiftedOperator d v) x
  rw [Anharmonic.position_power,lift_apply,lift_apply,lift_apply,shifted_eval,potential,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
  ring

/-- All fixed powers intertwine under the same embedding. -/
theorem power_lift (d n : ℕ) (v : Packet) :
    (shiftedWave d ^ n) (lift v) = lift ((shiftedOperator d ^ n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' (shiftedOperator d),Module.End.mul_apply,Module.End.mul_apply,
      ih,shifted_lift]

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
