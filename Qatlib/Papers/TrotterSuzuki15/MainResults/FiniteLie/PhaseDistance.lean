/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Potentials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Testing polynomial phases in the physical packet norm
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

/-- Polynomial phase at unit duration. -/
def kick (P : ℝ[X]) : Gate Packet := phase (fun x => P.eval x) (smooth_eval P)

/-- The real polynomial determines a unit-modulus multiplier. -/
theorem kick_apply (P : ℝ[X]) (v : Packet) (x : ℝ) :
    kick P v x = Complex.exp (((P.eval x:ℝ):ℂ)*Complex.I) * v x := rfl

/-- Addition of phase polynomials gives exact composition. -/
theorem kick_add (P Q : ℝ[X]) (v : Packet) :
    kick (P+Q) v = kick P (kick Q v) := by
  apply Packet.ext
  intro x
  simp only [kick_apply,eval_add,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]

/-- The action of a scaled polynomial is the original flow
at the corresponding signed duration. -/
theorem kick_smul (P : ℝ[X]) (s : ℝ) (v : Packet) :
    kick (s • P) v = (multiplier P).act s v := by
  apply Packet.ext
  intro x
  rw [kick_apply,smul_eq_C_mul,eval_mul,eval_C]
  rfl

/-- The L² size of the change in a specified packet. -/
def error (P : ℝ[X]) (v : Packet) := ‖kick P v - v‖

/-- A phase difference measures the distance between the two
corresponding actions on the same packet. -/
theorem error_sub (P Q : ℝ[X]) (v : Packet) :
    error (P-Q) v = ‖kick P v - kick Q v‖ := by
  rw [error,← (kick Q).norm_map (kick (P-Q) v - v),map_sub,← kick_add,add_sub_cancel]

/-- The difference phase inherits the two separate errors. -/
theorem sub_le (P Q : ℝ[X]) (v : Packet) :
    error (P-Q) v ≤ error P v + error Q v := by
  rw [error_sub,error,error,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
    dist_comm (kick Q v)]
  exact dist_triangle _ _ _

/-- The constant phase error is the scalar distance to one
times the Hilbert norm of the input. -/
theorem constant_error (r : ℝ) (v : Packet) :
    error (C r) v = ‖Complex.exp ((r:ℂ)*Complex.I)-1‖ * ‖v‖ := by
  rw [error,← norm_smul]
  apply congrArg norm
  apply Packet.ext
  intro x
  rw [sub_eval,kick_apply,eval_C,complex_eval,sub_mul,one_mul]

/-- A scalar multiple of a fixed polynomial tends to the
identity on every packet as the scalar tends to zero. -/
theorem small_scalar (P : ℝ[X]) (v : Packet) :
    Tendsto (fun r : ℝ => error (r • P) v) (𝓝 0) (𝓝 0) := by
  have hh := (multiplier P).origin v
  have h := hh.continuousAt.tendsto
  rw [(multiplier P).zero] at h
  simpa only [error,kick_smul] using! tendsto_iff_norm_sub_tendsto_zero.mp h

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
