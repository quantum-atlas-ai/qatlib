/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.RowMax
public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Lower
public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Ceiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact active height is independent of the closing basis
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

variable {d : ℕ} {B : ℝ} {γ : Index d → Index d → Index d → ℝ}

/-- The exact active height at time one is fixed by the pair
of active groups, independently of the chosen closing basis. -/
def pairHeight (d : ℕ) :=
  maximum (summands (d+1)) (totalFlow (d+1)) input 1 0

/-- The trajectory used to define the two heights agrees with
the explicit multiplier on the original domain. -/
theorem orbit (h : Presentation (summands (d+1)) (family d B) γ)
    (s : ℝ) (v : Packet) :
    h.flow.act s v = (totalFlow (d+1)).act s v := by
  have hu : Generated ((summands (d+1)).map Flow.gen).sum
      (fun t => extend ((totalFlow (d+1)).act t)) := by
    rw [sum_gen]
    exact (totalFlow _).generated
  exact Completion.coe_injective Packet ((h.trajectory hu v s).symm.trans (extend_coe _ _))

/-- Rescaling all nonactive directions leaves the active
height unchanged. -/
theorem height_eq (h : Presentation (summands (d+1)) (family d B) γ) :
    h.activeHeight input 1 = pairHeight d := by
  simp only [Presentation.activeHeight,pairHeight,maximum,values,orbit h]

/-- The derivative of the normalized bump cannot vanish. -/
theorem derivative_pos : 0 < ‖drift.gen input‖ := by
  apply norm_pos_iff.mpr
  intro h
  change diff input = 0 at h
  have hd (x : ℝ) : HasDerivAt input 0 x := by
    have hv := input.derivative x
    rwa [h,zero_eval] at hv
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) 0 1
  have hz : cutoff seed 1 = 0 := by
    rw [cutoff_eval,seed.zero_of_le_dist,Complex.ofReal_zero]
    norm_num [seed,Real.dist_eq]
  rw [input,real_eval,real_eval,seed_one,hz,mul_one,mul_zero] at hc
  exact (Complex.ofReal_ne_zero.mpr (inv_ne_zero seed_positive.ne')) hc

/-- A single positive lower bound works for every degree. -/
theorem height_lower (hd : 0 < d) : ‖drift.gen input‖ ≤ pairHeight d := by
  obtain ⟨γ,h,_⟩ := prescribed hd zero_lt_one
  rw [← height_eq h]
  have hm := h.invariant.represents.exact.measured input
    (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) drift
    (by simp [summands]) [] (by simp)
  rw [h.flow.zero] at hm
  exact hm

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
