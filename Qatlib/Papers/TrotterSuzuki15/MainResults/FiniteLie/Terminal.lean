/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite independent chain of actual multiplication generators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

/-- The highest nonzero derivative of a monomial acts as a
nonzero imaginary scalar on the test packet. -/
theorem terminal (d : ℕ) : direction d d ≠ 0 := by
  intro hz
  have h := congrArg (fun A : Operator Packet => A (cutoff seed) 0) hz
  simp only [direction,power,iterate_derivative_X_pow_eq_C_mul,Nat.sub_self,pow_zero,
    mul_one,Nat.descFactorial_self,symbol_apply,eval_C,seed_one,
    LinearMap.zero_apply,zero_eval] at h
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')) Complex.I_ne_zero) h

/-- The next derivative vanishes on the whole common domain. -/
theorem exhausted (d : ℕ) : direction d (d+1) = 0 := by
  apply LinearMap.ext
  intro v
  apply Packet.ext
  intro x
  have he : derivative^[d+1+1] (power (d+1)) = 0 :=
    iterate_derivative_eq_zero (by simp [power])
  simp [direction,he,symbol_apply]

/-- The full chain of multiplication directions is linearly
independent over the reals. -/
theorem independent_chain (d : ℕ) : LinearIndependent ℝ (fun j : Fin (d+1) => direction d j.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  exact chain (ad drift.gen) (direction d 0) d (by rw [iterates];exact terminal d)
    (by rw [iterates,exhausted]) c (by simpa only [iterates] using hc) j

/-- The first derivative of the total potential is nonzero
whenever it occurs inside the chosen family. -/
theorem first_nonzero {d : ℕ} (hd : 0 < d) : direction d 1 ≠ 0 :=
  (independent_chain d).ne_zero ⟨1,by omega⟩

/-- Every two multiplication directions commute on the domain. -/
theorem commute (d i j : ℕ) : ad (direction d i) (direction d j) = 0 := by
  apply LinearMap.ext
  intro v
  apply Packet.ext
  intro x
  change (direction d i (direction d j v) - direction d j (direction d i v)) x = 0
  simp only [sub_eval,direction,symbol_apply]
  ring

/-- The second active operator is the total multiplication
direction minus the first active operator. -/
theorem back_eq (d : ℕ) :
    (backward (d+1)).gen = direction d 0 - drift.gen := backward_gen _

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
