/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A normalized real packet separated from every translate by the target phase
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge
open MeasureTheory
open scoped ContDiff



/-- A nonzero compactly supported packet within the plateau. -/
def seed : ContDiffBump (0:ℝ) := ⟨1/600,1/300,by norm_num,by norm_num⟩

/-- The seed packet is one at its center. -/
theorem seed_one : cutoff seed 0 = 1 := by
  rw [cutoff_eval,seed.one_of_mem_closedBall (Metric.mem_closedBall.mpr
    (by rw [dist_self]; exact seed.rIn_pos.le)),Complex.ofReal_one]

/-- The concrete L² norm of the seed is positive. -/
theorem seed_positive : 0 < ‖cutoff seed‖ := by
  apply norm_pos_iff.mpr
  intro h
  have he := congrArg (fun f : Packet => f 0) h
  rw [seed_one,zero_eval] at he
  exact one_ne_zero he

/-- A normalized initial state. -/
def input : Packet := ‖cutoff seed‖⁻¹ • cutoff seed

/-- Normalization for the Hilbert norm. -/
theorem input_norm : ‖input‖ = 1 := by
  rw [input,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ seed_positive.ne']

/-- The normalized packet has only real values. -/
theorem input_real (x : ℝ) : (input x).im = 0 := by
  simp [input]

/-- The normalized packet lies entirely inside the interval on
which the exact potential is one. -/
theorem input_inside : inside input := by
  have hs : inside (cutoff seed) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra h
    apply hx
    rw [cutoff_eval,seed.zero_of_le_dist,Complex.ofReal_zero]
    exact le_of_not_ge fun he => h (Metric.mem_closedBall.mpr he)
  rw [input,← Complex.coe_smul]
  exact hs.scalar _

/-- The target at time π/2 is the normalized imaginary packet. -/
theorem target_value : total.act (Real.pi/2) input = Complex.I • input := by
  rw [input_inside.orbit]
  simp [Complex.exp_pi_div_two_mul_I]

/-- Every translation of the initial state is real, so it remains
at distance at least one from the imaginary target. -/
theorem translation_far (s : ℝ) :
    1 ≤ ‖total.act (Real.pi/2) input - translation s input‖ := by
  rw [target_value]
  refine input_norm.symm.trans_le (Packet.mono fun x => ?_)
  rw [sub_eval,complex_eval,translation_eval]
  have hh := Complex.abs_im_le_norm (Complex.I * input x - input (x+s))
  rw [Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,input_real,input_real,
    mul_zero,one_mul,zero_add,sub_zero] at hh
  have h : (input x).re = input x := by
    apply Complex.ext <;> simp [input_real]
  exact (show ‖input x‖ = |(input x).re| by
    conv_lhs => rw [← h,Complex.norm_real,Real.norm_eq_abs]).trans_le hh

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
