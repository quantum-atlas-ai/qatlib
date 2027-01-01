/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.PhaseDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A pair of real-time groups with a polynomial derivative as their sum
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

/-- The phase defining the change of frame. -/
def power (d : ℕ) : ℝ[X] := X^d

/-- Opposite translation conjugated by the power phase. -/
def backward (d : ℕ) : Flow Packet :=
  reverseDrift (fun x => (power d).eval x) (smooth_eval (power d))

/-- Exactly two active generators, in source order. -/
def summands (d : ℕ) := [drift,backward d]

/-- The sum evolution is multiplication by the phase of the
derivative, with its physical real-time parameter. -/
def totalFlow (d : ℕ) := multiplier (power d).derivative

/-- The pointwise infinitesimal generator of the second pulse. -/
theorem backward_gen (d : ℕ) : (backward d).gen = (totalFlow d).gen - drift.gen := by
  unfold backward reverseDrift
  simp only [derivative_eval]
  rfl

/-- The two opposite spatial derivatives cancel exactly on the
common domain. -/
theorem sum_gen (d : ℕ) : ((summands d).map Flow.gen).sum = (totalFlow d).gen := by
  simp [summands,backward_gen]

/-- At duration one the actual total group gives the reference
derivative phase. -/
theorem full_action (d : ℕ) (v : Packet) :
    (totalFlow d).act 1 v = kick (power d).derivative v := by
  rw [totalFlow,← kick_smul,one_smul]

/-- In a frame with accumulated displacement s, a pulse of
duration t contributes two signed samples to the phase. -/
theorem one_reverse (d : ℕ) (s t : ℝ) (v : Packet) :
    translation s ((backward d).act t v) =
      kick (taylor s (power d) - taylor (s-t) (power d)) (translation (s-t) v) := by
  apply Packet.ext
  intro x
  simp only [backward,reverseDrift,translation_eval,twist_apply,phase_eval,
    phase_inverse,phasor,Pi.neg_apply,kick_apply,eval_sub,taylor_eval,Complex.ofReal_sub,
    sub_mul,Complex.exp_sub,Complex.ofReal_neg,neg_mul,Complex.exp_neg,div_eq_mul_inv,mul_assoc]
  simp only [sub_eq_add_neg,add_assoc]

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
