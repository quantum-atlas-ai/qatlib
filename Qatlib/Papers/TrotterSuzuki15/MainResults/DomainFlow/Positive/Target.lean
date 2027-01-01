/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Dynamics
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Relative
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stability of the target error under the cubic perturbation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge.Positive
open UniformSpace (Completion)
open scoped ContDiff

/-- Comparing two unit phases requires a smallness bound only
on their difference. -/
theorem phase_difference (a b : ℝ) (h : |a-b| ≤ 1) :
    ‖Complex.exp ((a:ℂ)*Complex.I) - Complex.exp ((b:ℂ)*Complex.I)‖ ≤ 2*|a-b| := by
  let z := (a:ℂ)*Complex.I
  let w := (b:ℂ)*Complex.I
  have he : Complex.exp z - Complex.exp w = (Complex.exp (z-w)-1)*Complex.exp w := by
    rw [sub_mul,← Complex.exp_add,sub_add_cancel,one_mul]
  have hh : ‖z-w‖ = |a-b| := by
    rw [show z-w = ((a-b:ℝ):ℂ)*Complex.I by rw [Complex.ofReal_sub,sub_mul],
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hw : ‖Complex.exp w‖ = 1 := by simp [w,Complex.norm_exp]
  rw [he,norm_mul,hw,mul_one,← hh]
  exact Complex.norm_exp_sub_one_le (hh.trans_le h)

/-- The exact target on the two-packet input changes by at most
eight times the small cubic coefficient. -/
theorem target_close :
    ‖(waves 0).act (Real.pi/2) mixed - total.act (Real.pi/2) mixed‖ ≤ 8*scale := by
  suffices ‖(waves 0).act (Real.pi/2) mixed - total.act (Real.pi/2) mixed‖ ≤
      8*scale*‖mixed‖ by simpa only [mixed_norm,mul_one] using this
  refine Packet.dominated (by unfold scale; positivity) (fun x => ?_)
  rw [sub_eval,motion]
  change ‖_ - Complex.exp ((((Real.pi/2)*deriv angle x : ℝ):ℂ)*Complex.I)*mixed x‖ ≤ _
  by_cases hx : mixed x = 0
  · simp [hx]
  rw [← sub_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hp : 0 < Real.pi/2 := by positivity
  have hs : |Real.pi/2*field 0 x - Real.pi/2*deriv angle x| ≤ 4*scale := by
    rw [← mul_sub, abs_mul,abs_of_nonneg hp.le]
    exact (mul_le_mul (show Real.pi/2 ≤ 2 by linarith [Real.pi_lt_four]) (potential_change hx)
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  exact (phase_difference _ _ (hs.trans (by norm_num [scale]))).trans (by linarith)

/-- Every phase-adjusted perturbed target is uniformly separated
from all translations of the initial vector. -/
theorem target_far (c : ℂ) (hc : ‖c‖ = 1) (s : ℝ) :
    249/1000 ≤ ‖c • (waves 0).act (Real.pi/2) mixed - translation s mixed‖ := by
  have h := mixed_far c hc s
  rw [← sub_add_sub_cancel _ (c • (waves 0).act (Real.pi/2) mixed)] at h
  have ht := h.trans (norm_add_le _ _)
  rw [← smul_sub,norm_smul,hc,one_mul,norm_sub_rev (total.act _ _)] at ht
  have hs := target_close
  unfold scale at hs
  linarith

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
